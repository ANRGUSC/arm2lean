"""Rebuild pinned adapted Rattle ports. Bind each instruction and constant pool."""
import csv
from hashlib import sha256
import json
from pathlib import Path
import struct
from elftools.elf.elffile import ELFFile
from benchmarks import run
from arm2lean.elf import Image

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks"
POOL = ROOT / "campaign" / "pools.json"

def rows():
    pools = json.loads(POOL.read_text())
    with (BENCH / "results.tsv").open() as f:
        records = list(csv.DictReader(f, delimiter="\t"))
    if len(records) != 100 or len({r["id"] for r in records}) != 100:
        raise ValueError("expected 100 distinct ports")
    return [dict(r, **pools) for r in records]

def rebuild(diverse, directory):
    directory.mkdir(parents=True, exist_ok=True)
    manifest, source, _ = run.sources(diverse)
    records = rows()
    if [(r["id"],r["family"]) for r in records] != [(r["id"],r["category"]) for r in manifest]:
        raise ValueError("contract manifest differs from benchmark")
    (directory / "ports.rs").write_text(source)
    paths = []
    for arch, target in zip(("a64","rv32"), run.TARGETS):
        path = run.build(directory, target)
        paths.append(path)
        with path.open("rb") as f:
            elf = ELFFile(f)
            pool = elf.get_section_by_name(".rodata")
            expected = records[0]
            if (pool.data().hex() != expected[arch+"_rodata"] or
                pool["sh_addr"] != int(expected[arch+"_base"],16)):
                raise ValueError("unexpected constant pool")
            image = run.Image(path, arch=="a64")
            if bytes(image.cpu.mem_read(pool["sh_addr"], pool["sh_size"])) != pool.data():
                raise ValueError("constant pool mapping mismatch")
            static = Image(path.read_bytes()) if arch=="a64" else None
            for r in records:
                pc, words, _ = image.describe(r["id"])
                if (pc,words) != (r[arch+"_pc"],r[arch+"_words"]):
                    raise ValueError(f"{arch} {r['id']} code changed")
                if static:
                    fn = static.extract("app_"+r["id"])
                    if fn.address != int(pc,16) or list(fn.words()) != [int(w,16) for w in words.split()]:
                        raise ValueError("symbol mapping mismatch")
        print(target, sha256(path.read_bytes()).hexdigest())
    return paths
