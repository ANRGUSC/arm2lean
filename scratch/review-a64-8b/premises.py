"""Which premises does the judge accept? Uses the proof of gain_add. NOT FOR MERGING."""
import json, pathlib, subprocess as sp, sys, tempfile
sys.path[:0] = ['.', 'tools/cohort']
from tools.prove import core
S = pathlib.Path('scratch/review-a64-8b'); out = pathlib.Path(tempfile.mkdtemp())
m, c, k = 'Proof.Image', 'Proof.Contract', 'att.contract'
n, before = core.prepare(out, S / 'gain_add.elf', json.loads((S / 'two.json').read_text()), S / 'gain_add.lean', m, c)
row, o, f = core.decide(out, m, c, k, before)
print('row', row)
def show(name, stmt, proof, *more):
    t = f'import Arm64.Prove\nimport {m}_meets\nimport {m}_start\nimport {c}\nnamespace {m}\nopen Arm64.Machine\ntheorem {name} {stmt} := {proof}\nend {m}\n'
    o, _, _, why = core.compile_module(out, f'{m}_{name}', t, 200)
    print(name, 'compiled' if not why else f'NOT compiled {why} {o[-600:]}')
    if not why: print('  judge:', core.judge(out, m, c, k, [(f'{m}_{name}', f'{m}.{name}'), *more], before)[:2])
A = f'image signature {k}'
other = [(f'{m}_meets', f'{m}.meets'), (f'{m}_start', f'{m}.start')]
wit = (f'{m}_callable', f'{m}.callable')
print('start with witness', core.judge(out, m, c, k, [other[1], other[0], wit], before)[:2])
print('start without witness', core.judge(out, m, c, k, [other[1], other[0]], before)[:2])
show('extra', f'(h : MeetsContractAnyData {A}) : MeetsContractAnyData {A}', 'h', *other, wit)
show('extra2', f'(h : (1 : Nat) = 1) : MeetsContractStartData image startData signature {k}', 'start', *other, wit)
show('longer', f': MeetsContractStartData image (startData ++ startData) signature {k}', 'MeetsContractStartData.mono (fun x h => List.mem_append_left _ h) start', *other, wit)
show('alias', f': (fun d => MeetsContractStartData image d signature {k}) startData', 'start', *other, wit)
