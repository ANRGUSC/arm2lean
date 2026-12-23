"""Run python -m campaign.heldout to emit compiler versions and code for replay."""
import csv
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import capstone as cs
from elftools.elf.elffile import ELFFile


# Only x, y and z are free. All have type BitVec 32.
SPECS = {
    "rgb565": "((x &&& 248#32) <<< 8) ||| ((y &&& 252#32) <<< 3) ||| ((z >>> 3) &&& 31#32)",
    "opaque": "x ||| 0xff000000#32",
    "realpha": "(x &&& 0xffffff#32) ||| (y <<< 24)",
    "contrast": "if (x &&& 128#32) == 0#32 then 0#32 else 255#32",
    "gray8": "(x &&& 255#32) * 65793#32",
    "luma": "(2#32 * (x &&& 255#32) + 5#32 * (y &&& 255#32) + (z &&& 255#32)) >>> 3",
    "rgb_delta": ("let a := x &&& 255#32; let b := y &&& 255#32; "
                  "if BitVec.ult a b then b - a else a - b"),
    "alpha_blend": "((x &&& 255#32) + (y &&& 255#32) + 1#32) >>> 1",
    "negative_rgb": "x ^^^ 0xffffff#32",
    "xy_tile": "((y &&& 1023#32) <<< 10) ||| (x &&& 1023#32)",
    "sat_inc": "if x == 0xffffffff#32 then x else x + 1#32",
    "sat_dec": "if x == 0#32 then 0#32 else x - 1#32",
    "heartbeat": "((x - y) >>> 10) &&& 1#32",
    "prescaler": "(x >>> 8) + (if (x &&& 255#32) == 0#32 then 0#32 else 1#32)",
    "tick_gate": "if BitVec.ule z (x - y) then x else y",
    "bcd_value": "10#32 * ((x >>> 4) &&& 15#32) + (x &&& 15#32)",
    "divisor": "1#32 <<< (x &&& 15#32)",
    "pulse_len": "(y - x) &&& 65535#32",
    "tick_phase": "(x + y) &&& 127#32",
    "next_epoch": "(x &&& 0xfffffc00#32) + 1024#32",
    "zone": "if BitVec.ult x 20#32 then 0#32 else if BitVec.ult x 100#32 then 1#32 else 2#32",
    "thermostat": ("if BitVec.ult 90#32 x then 0#32 else "
                   "if BitVec.ult x 70#32 then 1#32 else y &&& 1#32"),
    "trip": "if BitVec.ult y x && BitVec.ult z x then 1#32 else 0#32",
    "valid_range": "if BitVec.ule y x && BitVec.ule x z then 1#32 else 0#32",
    "polarity": "(x >>> 31) ^^^ (y >>> 31)",
    "half_gain": "(x >>> 1) + y",
    "priority": "if x != 0#32 then x else if y != 0#32 then y else z",
    "distance": "if BitVec.ult x y then y - x else x - y",
    "deadband": "if BitVec.ule 100#32 x && BitVec.ule x 110#32 then 105#32 else x",
    "panic_stop": "if (x &&& y) == 0#32 then z else 0#32",
    "lowest": "x &&& (-x)",
    "drop_lowest": "x &&& (x - 1#32)",
    "is_single": "if (x != 0#32) && ((x &&& (x - 1#32)) == 0#32) then 1#32 else 0#32",
    "write_mask": "x ^^^ ((x ^^^ y) &&& z)",
    "common": "(x &&& y) ||| (y &&& z) ||| (x &&& z)",
    "new_events": "y &&& (~~~x)",
    "conflict": "if (x &&& y &&& z) == 0#32 then 0#32 else 1#32",
    "mark": "x ||| (1#32 <<< (y &&& 31#32))",
    "test_bit": "(x >>> (y &&& 31#32)) &&& 1#32",
    "gray_code": "x ^^^ (x >>> 1)",
    "linear": "320#32 * y + x",
    "align64": "(x + 63#32) &&& 0xffffffc0#32",
    "page_offset": "(x &&& 4095#32) + y",
    "checkerboard": "((x >>> 3) ^^^ (y >>> 3)) &&& 1#32",
    "mirror": "639#32 - x",
    "padding": "(16#32 - (x &&& 15#32)) &&& 15#32",
    "fits": "if BitVec.ult x 640#32 && BitVec.ult y 480#32 then 1#32 else 0#32",
    "centroid": "BitVec.zeroExtend 32 ((BitVec.zeroExtend 64 x + BitVec.zeroExtend 64 y) >>> 1)",
    "translate": "x + (y <<< 16) + z",
    "scale_grid": "((x &&& 1023#32) <<< 2) + (y &&& 3#32)",
}


def cases() -> list[tuple[dict, str]]:
    clang = os.environ.get("CLANG", "clang")
    linker = os.environ.get("LD_LLD", "ld.lld")
    versions = {key: subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
                for key, exe in [("clang", clang), ("lld", linker)]}
    with tempfile.TemporaryDirectory() as tmp:
        obj, image = Path(tmp) / "tests.o", Path(tmp) / "tests.elf"
        subprocess.run([clang, "--target=aarch64-linux-gnu", "-ffreestanding", "-O2", "-c",
                        Path(__file__).with_suffix(".c"), "-o", obj], check=True)
        subprocess.run([linker, "-e", "rgb565", obj, "-o", image], check=True)
        with image.open("rb") as f:
            elf = ELFFile(f)
            section = elf.get_section_by_name(".text")
            data = section.data()
            symbols = {s.name: (s["st_value"], s["st_size"])
                       for s in elf.get_section_by_name(".symtab").iter_symbols()
                       if s["st_info"]["type"] == "STT_FUNC"}
            if symbols.keys() != SPECS.keys() or len(SPECS) != 50:
                raise ValueError("expected the 50 frozen C symbols")
            decoder = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_ARM)
            results = []
            for name, spec in SPECS.items():
                pc, size = symbols[name]
                offset = pc - section["sh_addr"]
                code = data[offset:offset+size]
                ops = [i.mnemonic for i in decoder.disasm(code, pc)]
                if offset < 0 or not size or len(ops) * 4 != size:
                    raise ValueError(f"incomplete disassembly of {name}")
                words = " ".join(f"{w:08x}" for w, in struct.iter_unpack("<I", code))
                row = dict(id=name, a64_pc=f"{pc:x}", a64_words=words,
                           a64_ops=" ".join(ops), **versions)
                results.append((row, f"({spec})"))
            return results


if __name__ == "__main__":
    rows = [row for row, _ in cases()]
    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
