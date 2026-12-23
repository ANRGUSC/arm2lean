"""Summarize the proofs, independently rechecking source hashes and axiom logs."""
from hashlib import sha256
import json
from pathlib import Path
from campaign.machine import ROOT, audit
from campaign.images import rows

EXAMPLES = ("max", "threshold", "median", "mac", "window", "midpoint", "packet", "fir")


def entries(directory):
    for item in json.loads((directory / "report.json").read_text()):
        name = item["id"]
        source = (directory / (name+".lean")).read_text()
        log = (directory / (name+".log")).read_text()
        digest = sha256(source.encode()).hexdigest()
        if item["status"] != "proved" or digest != item["sha256"] or audit(name, source, log) != item["axioms"]:
            raise ValueError("stale proof or failed audit for "+name)
        deps = item["axioms"]
        yield [name, "proved", "proved", "proved",
               *["native" if "_native" in deps[stage] else "standard"
                 for stage in ("a64_machine", "rv32_machine", "linked_portable")], digest]


def ledger(rattle):
    ports = list(entries(ROOT))
    examples = [r for name in EXAMPLES for r in entries(rattle/name)]
    if [r[0] for r in ports] != [r["id"] for r in rows()]:
        raise ValueError("incomplete ports")
    if len(examples) != 10 or len({r[0] for r in examples}) != 10:
        raise ValueError("incomplete Rattle results")
    print("suite", "function", "a64_linked", "rv32_linked", "linked_portable",
          "a64_lifting", "rv32_lifting", "pair_checker", "lean_sha256", sep="\t")
    for suite, records in [("ports", ports), ("rattle", examples)]:
        for record in records:
            print(suite, *record, sep="\t")


if __name__ == "__main__":
    ledger(Path("build/rattle"))
