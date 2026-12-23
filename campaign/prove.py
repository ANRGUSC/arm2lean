"""Generate a fresh Lean file for each symbolic comparison and audit its result."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time

from campaign.images import rows
from campaign.specs import spec
from campaign import rv32

HEADER = """import Std
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
"""

def render(row, expected, targets, timeout, guard_proof=None):
    tag = 'Port_' + row['id']
    if not re.fullmatch(r'Port_[a-zA-Z0-9_]+', tag):
        raise ValueError('invalid identifier')
    lines = [HEADER, f'namespace {tag}', 'variable (x y z : BitVec 32)',
             f'def contract (x y z : BitVec 32) : BitVec 32 := {expected}']
    for target in targets:
        if target == 'a64':
            from campaign import a64 as lifter
        else:
            lifter = rv32
        expr = lifter.lift(row)
        guard = getattr(lifter,'valid',lambda row:'true')(row)
        lines += [f"-- {row[target+'_pc']}  {row[target+'_words']}",
                  f"def {target} (x y z : BitVec 32) : BitVec 32 := {expr}"]
        tac = f'bv_decide (config := {{ timeout := {timeout} }})'
        if guard != 'true':
            lines += [f'theorem {target}_safe : {guard} = true := by', (guard_proof or '  '+tac),
                      f'#print axioms {target}_safe']
        from campaign import armproof, rvproof
        body = (armproof if target=='a64' else rvproof).tactic(row)
        if row['id'].startswith('rattle_') and ' * ' in expr and ' * ' in expected:
            body = 'first | (simp only [BitVec.mul_comm]; done) | bv_decide'
        body = body.replace('bv_decide',tac).replace('\n','\n  ')
        lines += [f'theorem {target}_correct : {target} x y z = contract x y z := by',
                  f'  unfold {target} contract', '  '+body, f'#print axioms {target}_correct']
    if len(targets)==2:
        lines += ['theorem portable : a64 x y z = rv32 x y z :=',
                  '  (a64_correct x y z).trans (rv32_correct x y z).symm',
                  '#print axioms portable']
    lines += ['end '+tag, '']
    return '\n'.join(lines)

def check(job):
    name, src, path, wall = job
    start = time.monotonic()
    path.write_text(src)
    try:
        run = subprocess.run(['lean','-j1','-M1800','-s65536','-DwarningAsError=true',str(path)],
                             capture_output=True,text=True,timeout=wall)
        out = run.stdout+run.stderr
        code = run.returncode
    except subprocess.TimeoutExpired:
        out,code='wall timeout',124
    path.with_suffix('.log').write_text(out)
    audits = re.findall(r"depends on axioms: \[(.*?)\]",out,re.S)
    dependencies = {a.strip() for group in audits for a in group.split(',')}
    extra = dependencies - {'propext','Classical.choice','Quot.sound'}
    allowed = all(re.fullmatch(r'(?:rv32|a64)_(?:correct|safe)\._native\.bv_decide\.ax_\d+_\d+',a) for a in extra)
    ok = code==0 and bool(audits) and len(audits)==src.count('#print axioms') and allowed
    status = 'proved' if ok else 'failed'
    print(name, status, round(time.monotonic()-start,2),flush=True)
    return dict(id=name,status=status,sha256=sha256(src.encode()).hexdigest(),axioms=audits)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('diverse',type=Path)
    p.add_argument('--mode',choices=['a64','rv32','both','heldout'],default='both')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--only',nargs='+')
    p.add_argument('--timeout',type=int,default=90)
    p.add_argument('--wall',type=int,default=240)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    root=args.output or Path('build')/args.mode
    root.mkdir(parents=True,exist_ok=True)
    targets=['a64','rv32'] if args.mode=='both' else ['a64' if args.mode=='heldout' else args.mode]
    if args.mode=='heldout':
        from campaign.heldout import cases
        pairs=cases()
    else:
        pairs=[(r,spec(dict(r,category=r['family']),args.diverse)) for r in rows()]
    (root/'report.json').unlink(missing_ok=True)
    jobs=[]
    report=[]
    for row,expected in pairs:
        name=row['id']
        if args.only and name not in args.only: continue
        if not re.fullmatch('[a-zA-Z0-9_]+',name): raise ValueError('invalid id')
        path=root/(name+'.lean')
        try:
            src=render(row,expected,targets,args.timeout)
        except (ValueError,NotImplementedError,KeyError) as e:
            report.append(dict(id=name,status='unsupported',error=str(e)))
            print(name,'unsupported',str(e))
            continue
        jobs.append((name,src,path,args.wall))
    with ThreadPoolExecutor(args.jobs) as pool:
        report.extend(pool.map(check,jobs))
    passed=sum(r['status']=='proved' for r in report)
    (root/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(f'{passed}/{len(report)} proofs accepted')
    if passed!=len(report) or not report or (args.only and set(args.only)!={r['id'] for r in report}):
        raise SystemExit(1)

if __name__=='__main__':
    main()
