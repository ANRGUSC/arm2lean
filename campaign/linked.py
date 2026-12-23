"""Check the actual loadable bytes independently of disassembly and lifting."""
import struct
from pathlib import Path
from elftools.elf.elffile import ELFFile
from benchmarks.run import TARGETS
from campaign.images import rows


def mapped(elf, address, length, flags):
    if not length or address % 4 or length % 4:
        raise ValueError("expected aligned word data")
    segments = [s for s in elf.iter_segments(type="PT_LOAD")
                if s["p_vaddr"] < address + length and address < s["p_vaddr"] + s["p_memsz"]]
    if len(segments) != 1 or segments[0]["p_flags"] != flags:
        raise ValueError("ambiguous or unexpected load permissions")
    segment = segments[0]
    offset = address - segment["p_vaddr"]
    if offset < 0 or offset + length > segment["p_filesz"]:
        raise ValueError("missing file-backed bytes")
    return segment.data()[offset:offset+length]


def bind(path, arch, records):
    machine, bits = {"a64": ("EM_AARCH64", 64), "rv32": ("EM_RISCV", 32)}[arch]
    with path.open("rb") as f:
        elf = ELFFile(f)
        if (elf["e_type"], elf["e_machine"], elf.elfclass, elf.little_endian) != (
                "ET_EXEC", machine, bits, True):
            raise ValueError("unexpected ELF format")
        symbols = elf.get_section_by_name(".symtab")
        pool = elf.get_section_by_name(".rodata")
        base, length = pool["sh_addr"], pool["sh_size"]
        data = mapped(elf, base, length, 4)
        occupied = set()
        for row in records:
            if (base, data) != (int(row[arch+"_base"], 16), bytes.fromhex(row[arch+"_rodata"])):
                raise ValueError("constant pool mismatch")
            name = "app_" + row["id"]
            sym, = symbols.get_symbol_by_name(name)
            pc, size = sym["st_value"], sym["st_size"]
            if sym["st_info"]["type"] != "STT_FUNC" or pc != int(row[arch+"_pc"], 16):
                raise ValueError("unexpected symbol " + name)
            code = mapped(elf, pc, size, 5)
            words = b"".join(struct.pack("<I", int(w, 16)) for w in row[arch+"_words"].split())
            if code != words:
                raise ValueError("code mismatch for " + name)
            addresses = range(pc, pc+size, 4)
            if not occupied.isdisjoint(addresses):
                raise ValueError("overlapping functions")
            occupied.update(addresses)
        print(f"{arch} bound {len(records)} symbols, {len(occupied)} instructions, {length} pool bytes")


def check(directory):
    records = rows()
    for arch, target in zip(("a64", "rv32"), TARGETS, strict=True):
        path = directory / (target + ".elf")
        bind(path, arch, records)
        for field in ("pc", "words", "rodata"):
            bad = records[0].copy()
            key = arch + "_" + field
            bad[key] = bad[key][:-1] + format(int(bad[key][-1], 16) ^ 1, "x")
            try:
                bind(path, arch, [bad])
            except ValueError:
                continue
            raise AssertionError("accepted mutated " + key)
    return records


if __name__ == "__main__":
    check(Path("build/native"))
