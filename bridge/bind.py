"""Ask Lean to compare the imported definitions with the actual fixture bytes."""
import csv
from pathlib import Path
from arm2lean.elf import Image

print("import Arm2Lean\nimport DiffRV\nimport PwmRV\nopen Arm2Lean")
def check_arm(name, words):
    print(f"example : {name} = {list(words)} := rfl")

for path, name in [("bigger", "umaxWords"), ("rust_bigger", "rustMaxWords")]:
    check_arm(name, Image(Path(f"examples/{path}.elf").read_bytes()).extract("bigger").words())

with open("benchmarks/results.tsv") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
for key, name, module in [("pwm_us", "pwmWords", "PwmRV"),
                          ("difference", "differenceWords", "DiffRV")]:
    row, = [row for row in rows if row["id"] == key]
    check_arm(name, (int(w, 16) for w in row["a64_words"].split()))
    pc = int(row["rv32_pc"], 16)
    cells = [tuple(int(w, 16).to_bytes(4, "little")) for w in row["rv32_words"].split()]
    print(f"example : {module}.image = (⟨{pc}, {pc}, {cells}⟩ : RV2Lean.Image) := rfl")
