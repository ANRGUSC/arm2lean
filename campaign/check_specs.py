"""Run python -m campaign.check_specs PATH_TO_DIVERSE with lean on PATH."""
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import z3

from .specs import contract, expression, load_contracts


def check(diverse: Path):
    rng = random.Random(145)
    edges = [0, 1, 15, 16, 31, 32, 127, 128, 255, 256, 32767, 32768, 65535,
             65536, 0x7fffffff, 0x80000000, 0xffffffff, 0x80808080]
    vectors = [(n, n, n) for n in edges] + [(n, ~n & 0xffffffff, i) for i, n in enumerate(edges)]
    vectors.extend(tuple(rng.getrandbits(32) for _ in range(3)) for _ in range(60))
    lines = ["import Std", "set_option linter.unusedVariables false",
             "def inputs : List (BitVec 32 × BitVec 32 × BitVec 32) := [" +
             ", ".join(f"({x},{y},{z})" for x, y, z in vectors) + "]"]
    expected = {}
    variables = z3.BitVecs("x y z", 32)
    for row in load_contracts(diverse)[0]:
        name = row["id"]
        term = contract(row, diverse)
        lines.append(f"def spec_{name} (x y z : BitVec 32) : BitVec 32 := {expression(term)}")
        lines.append(f"#eval inputs.map fun (x,y,z) => (spec_{name} x y z).toNat")
        expected[name] = []
        for inputs in vectors:
            subst = [(key, z3.BitVecVal(n, 32)) for key, n in zip(variables, inputs)]
            expected[name].append(z3.simplify(z3.substitute(term, *subst)).as_long())
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Specs.lean"
        path.write_text("\n".join(lines))
        result = subprocess.run(["lean", path], text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise ValueError(result.stdout)
    actual = json.loads("[" + result.stdout.strip().replace("]\n[", "],[") + "]")
    for (name, values), line in zip(expected.items(), actual, strict=True):
        for inputs, want, got in zip(vectors, values, line, strict=True):
            if got != want:
                raise ValueError(f"{name}{inputs}: Lean {got}, Z3 {want}")
    print(f"{len(expected)} contracts × {len(vectors)} vectors matched")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
