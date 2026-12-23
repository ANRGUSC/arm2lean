"""Generate instruction-level proofs from pinned, freshly rebuilt linked images."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct
import subprocess

from campaign import linked, prove
from campaign.images import rebuild
from campaign.specs import spec

MODELS = {"a64": ("A64", "A64.run"), "rv32": ("RV32", "RV32.execute")}
ROOT = Path("build/instructions")


def prepare():
    out = ROOT / "Machine"
    out.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(ROOT.resolve())
    for module in ("A64", "RV32", "Lookup", "Control"):
        subprocess.run(["lean", "-DwarningAsError=true", "-o", out / (module+".olean"),
                        "Machine/"+module+".lean"], check=True)


def call(row, arch):
    """Build theorem statements directly from the checked bytes, outside both lifters."""
    pc = int(row[arch+"_pc"], 16)
    words = [int(w, 16) for w in row[arch+"_words"].split()]
    base = int(row[arch+"_base"], 16)
    pool = [w for w, in struct.iter_unpack("<I", bytes.fromhex(row[arch+"_rodata"]))]
    def literal(values):
        return "[" + ", ".join(f"0x{v:08x}" for v in values) + "]"
    interpreter = "A64.control" if arch == "a64" and row["id"].startswith("rattle_") else MODELS[arch][1]
    return f"{interpreter} {pc:#x} {literal(words)} {base:#x} {literal(pool)}"


# The two table lookups mask their index with 3. Exhaust the four actual
# possibilities in Lean without invoking native bit-vector proof checking.
TABLE_GUARD = """  have bound : (x &&& 3#32).toNat ≤ 3 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right (n := x.toNat) (m := 3)
  dsimp only
  generalize x &&& 3#32 = v at bound ⊢
  have cases4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    have alts : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
    rcases alts with h | h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
    · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq h)))
  rcases cases4 with h | h | h | h <;> subst v <;> decide"""


def render(row, expected):
    from campaign import machine_a64, machine_rv32
    tag = "Port_" + row["id"]
    prefix = prove.render(row, expected, list(MODELS), 90, TABLE_GUARD).removesuffix("end "+tag+"\n")
    if row["id"].startswith("rattle_"):
        arm = f"""def a64Exec (x y z : BitVec 32) := {call(row, 'a64')} x y z
theorem a64_machine (x y z : BitVec 32) : a64Exec x y z = some (a64 x y z) := by
  apply RV32.finish
  repeat' first | apply RV32.choose | exact rfl
#print axioms a64_machine"""
    else:
        arm = machine_a64.render(row)
    parts = ["import Machine.Lookup", "import Machine.Control", "import Machine.RV32", prefix,
             arm, machine_rv32.render(row)]
    for arch in MODELS:
        parts.append(f"""theorem {arch}_linked (x y z : BitVec 32) :
    {call(row, arch)} x y z = some (contract x y z) :=
  ({arch}_machine x y z).trans (congrArg some ({arch}_correct x y z))
#print axioms {arch}_linked""")
    parts.append(f"""theorem linked_portable (x y z : BitVec 32) :
    {call(row, "a64")} x y z =
    {call(row, "rv32")} x y z :=
  (a64_linked x y z).trans (rv32_linked x y z).symm
#print axioms linked_portable
end {tag}
""")
    return "\n".join(parts)


def audit(name, source, log):
    # A tactic can close a proof by reflexivity without any axioms.
    lines = re.findall(r"'Port_" + re.escape(name) +
                       r"\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", log, re.S)
    wanted = re.findall(r"^#print axioms (\w+)$", source, re.M)
    required = {"a64_machine", "rv32_machine", "a64_linked", "rv32_linked", "linked_portable"}
    if not required.issubset(wanted) or [n for n, _ in lines] != wanted:
        raise ValueError("incomplete proof audit")
    deps = {a.strip() for _, group in lines for a in group.split(",") if a.strip()}
    extra = deps - {"propext", "Classical.choice", "Quot.sound"}
    if any(not re.fullmatch(r"(?:rv32|a64)_correct\._native\.bv_decide\.ax_\d+_\d+", a)
           for a in extra):
        raise ValueError("unexpected proof dependencies "+str(extra))
    audits = dict(lines)
    if any("_native" in audits[arch+"_machine"] for arch in MODELS):
        raise ValueError("instruction correspondence used native evaluation")
    return audits


def check(job, directory=ROOT):
    row, expected = job
    name = row["id"]
    src = render(row, expected)
    path = directory / (name+".lean")
    path.write_text(src)
    run = subprocess.run(["lean", "-j1", "-M2600", "-s65536", "-DwarningAsError=true", path],
                         capture_output=True, text=True, timeout=300)
    log = run.stdout + run.stderr
    path.with_suffix(".log").write_text(log)
    result = dict(id=name, sha256=sha256(src.encode()).hexdigest(), status="failed")
    try:
        if run.returncode:
            raise ValueError(f"Lean exited {run.returncode}")
        result.update(axioms=audit(name,src,log), status="proved")
    except ValueError as error:
        result["error"] = str(error)
    print(name, result["status"], result.get("error",""), flush=True)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("diverse", type=Path)
    p.add_argument("--only", nargs="+")
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    report = ROOT/"report.json"
    report.unlink(missing_ok=True)
    directory = ROOT/"images"
    rebuild(args.diverse, directory)
    rows = linked.check(directory)
    if args.only:
        rows = [r for r in rows if r["id"] in args.only]
        if set(args.only) != {r["id"] for r in rows}:
            p.error("unknown function")
    prepare()
    jobs = [(r, spec(r, args.diverse)) for r in rows]
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(check, jobs))
    report.write_text(json.dumps(results, indent=2)+"\n")
    passed = sum(r["status"] == "proved" for r in results)
    print(f"{passed}/{len(rows)} paired linked proofs")
    if passed != len(rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
