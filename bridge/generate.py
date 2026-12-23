"""Generate Lean certificates for exact RV32 word slices, not whole images."""
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(sys.argv[1]).resolve() / "tools"))
import lift

with open("benchmarks/results.tsv") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
for key, name in [("pwm_us", "PwmRV"), ("difference", "DiffRV")]:
    row, = [row for row in rows if row["id"] == key]
    pc = int(row["rv32_pc"], 16)
    code = b"".join(int(x, 16).to_bytes(4, "little") for x in row["rv32_words"].split())
    module = lift.generate(code, name, selection=(pc, pc, 0, code), require_scalar=True)
    module = module.replace("ELF SHA-256", "RV32 slice SHA-256")
    Path(f"bridge/{name}.lean").write_text(module)
