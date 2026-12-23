"""Compile the frozen Rattle scalar ports and compare both ELFs to shared contracts."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

import capstone as cs
from elftools.elf.elffile import ELFFile
import unicorn as uc
import unicorn.arm64_const as arm
import unicorn.riscv_const as rv
import z3

HERE = Path(__file__).resolve().parent
TARGETS = ("aarch64-unknown-linux-gnu", "riscv32im-unknown-none-elf")
STOP = 0x4000000


def sources(root):
    ports = []
    for line in (HERE / "inputs.sha256").read_text().splitlines():
        digest, name = line.split()
        raw = (root / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"unexpected source hash for {name}")
        if name.endswith(".rt"):
            ports.append(raw.decode())
        elif name == "specifications.py":
            contracts = raw
        else:
            rows = list(csv.DictReader(raw.decode().splitlines(), delimiter="\t"))
    source = "\n".join(ports).replace("32.wrapping_add", "32u32.wrapping_add")
    names = set(re.findall(r"pub fn app_(\w+)\(", source))
    if len(names) != 100 or len(rows) != 100 or names != {r["id"] for r in rows}:
        raise ValueError("manifest does not match 100 ports")
    # Force a separate C-ABI entry for each port while inlining shared helpers.
    source = source.replace("pub fn _", "#[inline(always)] pub fn _")
    source = source.replace("pub fn app_", '#[no_mangle] pub extern "C" fn app_')
    specs = {}
    exec(compile(contracts, "specifications.py", "exec"), specs)
    return rows, "#![no_std]\n" + source, specs


def build(directory, target):
    host = subprocess.check_output(["rustc", "-vV"], text=True).split("host: ")[1].splitlines()[0]
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    linker = Path(sysroot) / "lib/rustlib" / host / "bin/rust-lld"
    obj, elf = directory / (target + ".o"), directory / (target + ".elf")
    flags = ["--sysroot", os.environ["RUST_SYSROOT"]] if "RUST_SYSROOT" in os.environ else []
    subprocess.run(["rustc", *flags, "--target", target, "--crate-type", "lib",
                    "--emit=obj", "-O", "-Cpanic=abort", "-Crelocation-model=static",
                    directory / "ports.rs", "-o", obj], check=True)
    subprocess.run([linker, "-flavor", "gnu", "-e", "app_abs", obj, "-o", elf], check=True)
    return elf


class Image:
    def __init__(self, path, aarch64):
        if aarch64:
            self.cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
            self.regs = [arm.UC_ARM64_REG_X0, arm.UC_ARM64_REG_X1, arm.UC_ARM64_REG_X2]
            self.link, self.sp, self.pc = arm.UC_ARM64_REG_LR, arm.UC_ARM64_REG_SP, arm.UC_ARM64_REG_PC
            self.disasm = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_ARM)
        else:
            self.cpu = uc.Uc(uc.UC_ARCH_RISCV, uc.UC_MODE_RISCV32)
            self.regs = [rv.UC_RISCV_REG_A0, rv.UC_RISCV_REG_A1, rv.UC_RISCV_REG_A2]
            self.link, self.sp, self.pc = rv.UC_RISCV_REG_RA, rv.UC_RISCV_REG_SP, rv.UC_RISCV_REG_PC
            self.disasm = cs.Cs(cs.CS_ARCH_RISCV, cs.CS_MODE_RISCV32)
        self.cpu.mem_map(STOP - 65536, 65536)
        self.cpu.mem_map(STOP, 4096, uc.UC_PROT_EXEC)
        self.cpu.reg_write(self.sp, STOP)
        self.cpu.reg_write(self.link, STOP)
        with path.open("rb") as file:
            elf = ELFFile(file)
            for seg in elf.iter_segments(type="PT_LOAD"):
                addr = seg["p_vaddr"]
                start = addr & ~4095
                size = (addr - start + seg["p_memsz"] + 4095) & ~4095
                self.cpu.mem_map(start, size, uc.UC_PROT_READ | (uc.UC_PROT_EXEC if seg["p_flags"] & 1 else 0))
                self.cpu.mem_write(addr, seg.data())
            self.symbols = {s.name[4:]: (s["st_value"], s["st_size"])
                            for s in elf.get_section_by_name(".symtab").iter_symbols()
                            if s.name.startswith("app_")}
        self.initial = self.cpu.context_save()

    def describe(self, name):
        address, size = self.symbols[name]
        code = bytes(self.cpu.mem_read(address, size))
        ops = [ins.mnemonic for ins in self.disasm.disasm(code, address)]
        if not size or len(ops) * 4 != size:
            raise ValueError(f"incomplete disassembly of {name}")
        words = " ".join(f"{x:08x}" for x, in struct.iter_unpack("<I", code))
        return f"{address:x}", words, " ".join(ops)

    def run(self, name, args):
        self.cpu.context_restore(self.initial)
        for reg, value in zip(self.regs, args):
            self.cpu.reg_write(reg, value)
        self.cpu.emu_start(self.symbols[name][0], STOP, count=4096)
        if self.cpu.reg_read(self.pc) != STOP or self.cpu.reg_read(self.sp) != STOP:
            raise ValueError(f"{name} failed to return with restored SP")
        return self.cpu.reg_read(self.regs[0]) & 0xffffffff


def vectors():
    edges = [0, 1, 2, 3, 7, 8, 15, 16, 17, 31, 32, 63, 64, 127, 128, 255,
             256, 1023, 32767, 32768, 65535, 65536, 0x7fffffff, 0x80000000,
             0xfffffffe, 0xffffffff]
    for x in edges:
        yield x, x, x
        yield x, (x + 1) & 0xffffffff, x ^ 0xffffffff
        yield x, 0, 1
    rng = random.Random(0xA6432)
    for _ in range(178):
        yield tuple(rng.getrandbits(32) for _ in range(3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("diverse", type=Path)
    parser.add_argument("--mutate", choices=("a64", "rv32"),
                        help="negative control: change pwm_us from x >> 4 to x >> 5")
    args = parser.parse_args()
    rows, source, specs = sources(args.diverse)
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        (directory / "ports.rs").write_text(source)
        images = [Image(build(directory, target), i == 0) for i, target in enumerate(TARGETS)]
    if args.mutate:
        index = int(args.mutate == "rv32")
        image = images[index]
        address, _ = image.symbols["pwm_us"]
        original, mutant = [(0x53047c00, 0x53057c00), (0x00455513, 0x00555513)][index]
        if image.cpu.mem_read(address, 4) != struct.pack("<I", original):
            raise ValueError("pwm_us encoding changed, cannot apply negative control")
        image.cpu.mem_write(address, struct.pack("<I", mutant))
    params = z3.BitVecs("x y v", 32)
    cases = list(vectors())
    records, failures = [], 0
    for row in rows:
        name, family = row["id"], row["category"]
        contract = specs[family](name, *params)
        counts = [0, 0]
        digest = hashlib.sha256()
        for args in cases:
            bindings = [(p, z3.BitVecVal(x, 32)) for p, x in zip(params, args)]
            expected = z3.simplify(z3.substitute(contract, *bindings)).as_long()
            digest.update(struct.pack("<4I", *args, expected))
            for i, image in enumerate(images):
                actual = image.run(name, args)
                if expected == actual:
                    counts[i] += 1
                else:
                    if failures < 10:
                        print(TARGETS[i], name, args, "expected", expected, "got", actual, file=sys.stderr)
                    failures += 1
        records.append([family, name, len(cases), *counts, digest.hexdigest(),
                        *images[0].describe(name), *images[1].describe(name)])
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["family", "id", "cases", "a64_pass", "rv32_pass", "oracle_sha256",
                     "a64_pc", "a64_words", "a64_ops", "rv32_pc", "rv32_words", "rv32_ops"])
    writer.writerows(records)
    if failures:
        raise SystemExit(f"{failures} mismatches")


if __name__ == "__main__":
    main()
