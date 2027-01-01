"""Development runs of the clean linked-record examples: run.py SECONDS [NAME=VALUE ...] NAME...   (JUDGE=1: the tool's own command.) Scratch."""
import json, os, pathlib, re, subprocess as sp, sys, tempfile, time
D = pathlib.Path(__file__).resolve().parent; ROOT = D.parents[1]
OUT = pathlib.Path(os.environ.get('ADHOC_OUT') or os.environ.get('LINKS_OUT') or '/tmp/links'); OUT.mkdir(parents=True, exist_ok=True)
sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
secs = int(sys.argv[1]); names = [a for a in sys.argv[2:] if '=' not in a]
for a in sys.argv[2:]:
    if '=' in a: os.environ[a.split('=')[0]] = a.split('=')[1]
from tools.prove import core
if os.environ.get('CAP'): core.LIMIT_MB = int(os.environ['CAP'])
os.environ['A64STAT'] = '1'
for n in names:
    c = n.replace('_last_fast_WRONG', '_first_fast').replace('_unordered_WRONG', '')
    log = OUT / f'{n}.steps'; log.unlink(missing_ok=True); os.environ['A64LOG'] = str(log)
    tmp = pathlib.Path(tempfile.mkdtemp(prefix='links'))
    if os.environ.get('JUDGE') == '1':
        t0 = time.time()
        r = sp.run([sys.executable, '-m', 'tools.prove', '--elf', D / f'elf/{c}.elf', '--signature', D / f'contracts/{n}.json', '--contract', D / f'contracts/{n}.lean', '--name', f'{n}.contract', '--out', tmp / 'p'], cwd=ROOT, capture_output=True, text=True)
        txt = (r.stdout + r.stderr).strip(); (OUT / f'{n}.judge').write_text(txt[-20000:])
        last = txt.split('\n')[-1]; row = json.loads(last[:last.rindex('}') + 1]) if '}' in last else {}
        line = f"{n} exit {r.returncode} " + str({k: row[k] for k in ('label', 'cause', 'claim', 'axioms', 'seconds', 'peak_mb') if k in row}) + f' wall {time.time() - t0:.0f}'
    else:
        core.prepare(tmp, D / f'elf/{c}.elf', json.load(open(D / f'contracts/{n}.json')), D / f'contracts/{n}.lean', 'Proof.Image', 'Proof.Contract')
        o, s, p, why = core.compile_module(tmp, 'Proof.X', core.theorem('Proof.Image', 'Proof.Contract', f'{n}.contract', 'meets', os.environ.get('CLAIM', 'MeetsContract'), os.environ.get('TAC', 'prove_contract')), secs)
        (OUT / f'{n}.out').write_text(o[:150000])
        line = f"{n} {why or 'proved (not judged)'} {s} s {p} MB"
    if log.exists():
        t = log.read_text(errors='replace'); ls = t.split('\n')
        line += f" steps {sum(' pc ' in l for l in ls)}"
        keep = [l[:600] for l in ls if re.match(r'(walk|records|loop|with|questions|answer|split|post:|a fact|restart)', l)]
        (OUT / f'{n}.brief').write_text('\n'.join(keep[:300])); log.write_text(t[-90000:])
    print(line, flush=True); (OUT / 'summary.txt').open('a').write(line + '\n')
