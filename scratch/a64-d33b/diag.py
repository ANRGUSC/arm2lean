"""Diagnosis of one cohort function on a hosted runner (agent a64-d33). NOT FOR MERGING. Prints numbers and general causes only:
no term of a contract, no input, no name of the function's own definitions.
    diag.py ID SECONDS [NAME=VALUE ...] MODE...     MODE: base, or fold (recursive definitions of the precondition stay folded)"""
import os, pathlib, re, sys, tempfile, time, collections
ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
os.environ.setdefault('ARM2LEAN_WORK', os.environ.get('ADHOC_IMAGES', ''))
from tools.prove import core  # noqa: E402
from common import contract, contract_dir, work  # noqa: E402

OUT = pathlib.Path(os.environ.get('ADHOC_OUT', '/tmp'))
_print = print
def print(*a):  # numbers and general causes, also in a file of the run
    _print(*a); (OUT / 'diag.txt').open('a').write(' '.join(map(str, a)) + chr(10))

def recursive(text):
    """Definitions of the contract that call themselves, and the others."""
    parts = re.split(r'(?m)^(?=def |theorem |/--)', text); rec, flat = [], []
    for p in parts:
        m = re.match(r'def (\w+)', p)
        if m: (rec if len(re.findall(rf'\b{m.group(1)}\b', p)) > 1 else flat).append(m.group(1))
    return rec, flat

def main():
    fid, secs, rest = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    for k in [c for c in rest if '=' in c]:
        os.environ[k.split('=')[0]] = k.split('=')[1]; rest.remove(k)
    os.environ['A64STAT'] = '1'
    out = pathlib.Path(tempfile.mkdtemp(prefix='diag'))
    mod, con = f'Cohort.A64.{fid}', f'Cohort.Contracts.{fid}'
    core.prepare(out, work() / fid / 'image.elf', contract(fid), contract_dir(fid) / 'Contract.lean', mod, con)
    src = (contract_dir(fid) / 'Contract.lean').read_text(); rec, flat = recursive(src)
    print(fid, 'definitions of the contract that call themselves:', len(rec), 'others:', len(flat))
    for mode in rest:
        log = out / f'{mode}.steps'; log.unlink(missing_ok=True); os.environ['A64LOG'] = str(log)
        if mode == 'fold':
            ids = ', '.join(f'{fid}.{n}' for n in flat if n != 'post')
            tac = ('(a64_shape; a64_init; simp only [' + ids + ', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre; a64_facts; '
                   'try simp only [BitVec.toNat_setWidth, Nat.reducePow] at *; a64_facts; a64_run)')
        else: tac = 'prove_contract'
        o, s, peak, why = core.compile_module(out, f'{mod}_{mode}', core.theorem(mod, con, f'{fid}.contract', 'meets', 'MeetsContract', tac), secs)
        print(f'{fid} {mode}: {why or "proved (not judged)"} / {core.cause(o)}, {s} s, {peak} MB')
        lines = log.read_text(errors='replace').split('\n') if log.exists() else []
        pcs = [int(m.group(1)) for l in lines if (m := re.match(r'^\d+ pc (\d+) steps', l))]
        print('  steps', len(pcs), 'last addresses (offset in .text)', [hex(p - 0x10000000) for p in pcs[-4:]])
        print('  path ends', sum(l.startswith('post goal') for l in lines), 'splits', sum(l.startswith('split on') for l in lines))
        for l in lines:
            if re.match(r'^(loop|records) \d+: no summary: [a-z ]+', l): print('  ', re.match(r'^((loop|records) \d+: no summary: [a-z ]+)', l).group(1))
            if (m := re.match(r'^(loop|records) (\d+): no summary: at (\d+)#64: ([a-z ]+)', l)): print('   of', m.group(1), m.group(2), 'at', m.group(3), m.group(4), 'numbers in it', re.findall(r'(?<![A-Za-z#])\d+', l[m.end():])[:12], 'kinds', sorted(set(re.findall(r'<<<|>>>|&&&|extractLsb|setWidth|length|≤', l[m.end():]))))
            if re.match(r'^records \d+: strides', l): print('  ', l[:120])
        t0 = t = None; walks = []; ends = []; misfits = 0; fails = []
        for l in lines:
            m = re.match(r'^(\d{5,}) (pc|value|tt)', l)
            if m: t = int(m.group(1)); t0 = t0 or t
            elif re.match(r'^walk \d+: \d+ questions', l) and t: walks.append(round((t - t0) / 1000, 1))
            elif re.match(r'^walk \d+: #', l): misfits += 1; fails.append(re.sub(r'[^a-z ]', '', l.split(']')[-1])[:60])
            elif l.startswith('post goal') and t: ends.append(round((t - t0) / 1000, 1))
        print('  claims started', len(walks), 'at seconds', walks[:80], '| rounds that did not fit', misfits, fails[:4])
        print('  contract goals', len(ends), '| last at', ends[-1:] , '| seconds of the log', round((t - t0) / 1000, 1) if t else None)
        print('  arrivals at the return address', sum(p == 0 for p in pcs))
        i = o.find('error:')
        err = o[i:i + 200000] if i >= 0 else ''
        first = err.split('\n')[0]
        print('  first message:', next((t for p, t in ((r'no record fits', 'an arrival fits no record'), (r'not solved', 'contract goal not solved'), (r'unsolved goals', 'unsolved goals'), (r'bound not proved', 'memory bound not proved'), (r'outside', 'access not placed'),
              (r'unexpected|expected', 'syntax'), (r'unknown distance', 'store at an unknown distance'), (r'maximum recursion', 'recursion depth')) if re.search(p, err[:3000])), 'other'))
        hyps = err.split('⊢')[0]
        print('  facts at the failed access: precondition still folded in one hypothesis:', bool(re.search(rf'hpre : ', hyps)),
              '| upper bound on the count:', bool(re.search(r'x4\.toNat ≤ 16|toNat ≤ 16', hyps)), '| lower bound on the count:', 'hbnd' in hyps,
              '| length of region 1 known:', bool(re.search(r'B1\.length = ', hyps)), '| length of region 0 known:', bool(re.search(r'B0\.length = |B0b0', hyps)))
main()
