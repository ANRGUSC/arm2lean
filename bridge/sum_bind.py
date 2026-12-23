"""Emit kernel-checked identities for the two sum executable images."""
from pathlib import Path
from struct import Struct, iter_unpack, unpack_from
import sys

from arm2lean.elf import Image, region


def rv_image(raw):
    """Take the entire RV32 RX segment, starting exactly at the ELF entry."""
    header = Struct("<16sHHIIIIIHHHHHH")
    phdr = Struct("<IIIIIIII")
    ident, kind, arch, ver, entry, ph, _, flags, eh, pe, pn, *_ = header.unpack_from(raw)
    if (ident[:7] != b"\x7fELF\x01\x01\x01" or (kind, arch, ver, flags) != (2, 243, 1, 0)
            or (eh, pe) != (header.size, phdr.size)):
        raise ValueError("expected a linked little-endian RV32IM ELF")
    rx = []
    loads = []
    for tag, off, addr, _, size, span, perm, align in phdr.iter_unpack(region(raw, ph, pe*pn)):
        if tag in (2, 3):
            raise ValueError("dynamic ELF")
        if tag != 1:
            continue
        if (size > span or addr + span > 2**32 or off + size > len(raw)
                or (align and (align & (align-1) or (addr-off) % align))
                or any(addr < end and start < addr + span for start, end in loads)):
            raise ValueError("invalid or overlapping load segment")
        loads.append((addr, addr + span))
        if perm & 1:
            if perm != 5 or size != span or not size or addr != entry or addr % 4:
                raise ValueError("expected only RX text at the entry point")
            rx.append(region(raw, off, size))
    text, = rx
    return entry, list(iter_unpack("4B", text))


def main(paths):
    raw = Path("examples/sum.elf").read_bytes()
    arm = Image(raw).extract("sum")
    if arm.address != unpack_from("<Q", raw, 24)[0]:
        raise ValueError("expected ARM sum at ELF entry")
    print("import SumRV")
    print(f"example : Arm2Lean.Sum.image = {arm.words()} := rfl")
    for path in ["examples/rvsum.elf", *paths]:
        pc, cells = rv_image(Path(path).read_bytes())
        print(f"example : SumRV.image = (⟨{pc}, {pc}, {cells}⟩ : RV2Lean.Image) := rfl")


if __name__ == "__main__":
    main(sys.argv[1:])
