#!/bin/bash
# alone.sh NAME.. : by rounds alone, seconds and how it ended
cat > alone.py <<'P'
import sys, json, pathlib, time
sys.path.insert(0, '.')
from tools.prove import core
for n in sys.argv[1:]:
    d = pathlib.Path('scratch/r/x');  d = d if (d / f'contracts/{n}.json').exists() else pathlib.Path('examples/functions')
    t = pathlib.Path(f'alone_{n}').resolve(); t.mkdir()
    core.prepare(t, d / f'elf/{n}.elf', json.loads((d / f'contracts/{n}.json').read_text()), (d / f'contracts/{n}.lean').resolve(), 'Proof.Image', 'Proof.Contract')
    o, s, mb, why = core.compile_module(t, 'Proof.Image_meets', core.theorem('Proof.Image', 'Proof.Contract', f'{n}.contract', tactic='prove_contract_rounds'), 240)
    print(n, 'rounds alone:', 'PROVED' if why is None else f'not proved, {why}', s, mb, o.strip()[:700].replace('\n', ' / '), flush=True)
P
python3 alone.py "$@" > "$ADHOC_OUT/alone.txt" 2>&1; cut -c1-90 "$ADHOC_OUT/alone.txt"; exit 0
