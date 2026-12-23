"""Run with python -m campaign.check_lift a64|rv32 path/to/linked.elf from the repo root.

Requires Lean on PATH and benchmarks/requirements.txt. Compare actual Lean
evaluation with Unicorn, including independent verification of the frozen
output digests. This is an optional differential test of the Python lifter.
"""
import argparse
import hashlib
from pathlib import Path
import struct
import subprocess
import tempfile

from benchmarks.run import Image, vectors
from campaign import a64, rv32, images


def main(arch, elf):
    image = Image(elf, arch == "a64")
    lift = {"a64": a64.lift, "rv32": rv32.lift}[arch]
    rows = images.rows()
    for row in rows:
        data = bytes.fromhex(row[arch + "_rodata"])
        if image.cpu.mem_read(int(row[arch + "_base"], 16), len(data)) != data:
            raise ValueError("unexpected constant pool")
    cases = list(vectors())
    lines = ["import Std", "set_option linter.unusedVariables false"]
    for i, row in enumerate(rows):
        pc, words, _ = image.describe(row["id"])
        if (pc, words) != (row[arch + "_pc"], row[arch + "_words"]):
            raise ValueError(f"{arch} ELF differs for {row['id']}")
        lines.append(f"def fn{i} (x y z : BitVec 32) : BitVec 32 := {lift(row)}")

    lines.append("def main : IO Unit := do")
    lines.append("  let fns := #[" + ", ".join(f"fn{i}" for i in range(len(rows))) + "]")
    lines.append("  let cases := #[" + ", ".join(
        f"({x}#32, {y}#32, {z}#32)" for x, y, z in cases) + "]")
    lines.extend(["  for f in fns do", "    for (x, y, z) in cases do",
                  "      IO.println (f x y z).toNat"])
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "Replay.lean"
        source.write_text("\n".join(lines) + "\n")
        output = subprocess.check_output(["lean", "--run", source], text=True)
    values = list(map(int, output.splitlines()))
    if len(values) != len(rows) * len(cases):
        raise ValueError("unexpected result count")
    results = iter(values)
    for row in rows:
        digest = hashlib.sha256()
        for args in cases:
            lean = next(results)
            machine = image.run(row["id"], args)
            if lean != machine:
                raise ValueError(f"{row['id']}{args}: Lean {lean}, Unicorn {machine}")
            digest.update(struct.pack("<4I", *args, lean))
        if digest.hexdigest() != row["oracle_sha256"]:
            raise ValueError(f"oracle mismatch for {row['id']}")
    print(f"{len(values)} {arch} Lean evaluations matched Unicorn and {len(rows)} oracle digests")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=("a64", "rv32"))
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    main(args.arch, args.elf)
