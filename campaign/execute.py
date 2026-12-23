"""Run the Lean instruction interpreters on the same vectors as the native harness."""
from hashlib import sha256
import os
import struct
import subprocess

from benchmarks.run import vectors
from campaign.images import rows
from campaign.machine import ROOT, MODELS, call


def execute(records):
    tests = list(vectors())
    declarations = ["import Machine.A64", "import Machine.RV32",
                    "abbrev Program := BitVec 32 → BitVec 32 → BitVec 32 → Option (BitVec 32)"]
    names = []
    for row in records:
        for arch in MODELS:
            name = arch+"_"+row["id"]
            names.append(name)
            declarations.append(f"def {name} : Program := {call(row,arch)}")
    declarations.append("def programs : List Program := [" + ", ".join(names) + "]")
    declarations.append("def inputs : List (BitVec 32 × BitVec 32 × BitVec 32) := [" +
                        ", ".join(f"({x},{y},{z})" for x,y,z in tests) + "]")
    declarations.append("""def main : IO Unit := do
  for prog in programs do
    for (x, y, z) in inputs do
      match prog x y z with
      | none => throw (IO.userError "execution fault")
      | some w => IO.println w.toNat
""")
    path = ROOT/"Run.lean"
    path.write_text("\n".join(declarations))
    output = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", path],
                                     env=dict(os.environ, LEAN_PATH=str(ROOT.resolve())),
                                     timeout=240, text=True).splitlines()
    if len(output) != len(tests)*len(names):
        raise ValueError("unexpected result count")
    values = iter(map(int,output))
    for row in records:
        for arch in MODELS:
            digest = sha256()
            for xyz in tests:
                digest.update(struct.pack("<4I", *xyz, next(values)))
            if digest.hexdigest() != row["oracle_sha256"]:
                raise ValueError("interpreter disagrees with oracle for "+arch+" "+row["id"])
    print(f"Lean interpreters matched {len(output)} returns")


if __name__ == "__main__":
    execute(rows())
