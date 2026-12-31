"""Controls for the order of the load rule and the split into cases. Scratch, not for merging. r_*, q_*: the functions of the review of
cortexm2lean pull request 28; own_*: written here. Writes C, ELF, contracts, and compares model and code in unicorn."""
import json, pathlib, random, subprocess as sp, tempfile
O = pathlib.Path(__file__).resolve().parent; ROOT = O.parent; EX = O / 'ex'; EX.mkdir(exist_ok=True)
def tab(n, v): return f'static const b {n}[{len(v)}] __attribute__((section(".rodata.{n}"))) = {{{",".join(map(str, v))}}};\n'
C = '#include <stdint.h>\ntypedef uint32_t u; typedef uint8_t b;\n'
C += tab('turns', [k % 6 for k in range(100)]) + tab('cnt', [5*k%16 for k in range(100)]) + tab('odd', [(7*k+3)%251 for k in range(1200)])
C += tab('duty', [(9*k+4)%128 for k in range(64)]) + tab('gain', [(13*k+1)%200 for k in range(90)])
M = 2**32
def loop(r, n):
    for i in range(n): r = (r*3 ^ i) % M
    return r
def mix(x):
    s = 1
    for i in range(4): s = (s*5) ^ ((13*(x*x//32+i)+1) % 200)
    return s
F = {}
def f(n, ps, body, post, model): F[n] = (ps, body, 'o.ret.toNat == ' + post, model)
f('own_mixed', 2, 'return x<50?gain[((x*x)>>6)+(y&3)*9]:y;', 'if x < 50 then (13*(x*x/64+y%4*9)+1)%200 else y', lambda x, y: (13*(x*x//64+y%4*9)+1)%200 if x < 50 else y)
LOOP = 'if(x>=%d) return 0; u r=1; for(u i=0,n=%s;i<n;i++){ r=(r*3)^i; __asm__ volatile(""); } return r;'
f('r_shift', 2, 'return x<60?y<<cnt[(x*x)>>6]:0;', 'if x < 60 then (y*2^(x*x/64*5%16))%4294967296 else 0', lambda x, y: (y << (x*x//64*5%16)) % M if x < 60 else 0)
f('r_count', 1, LOOP % (72, 'cnt[(x*x)>>6]'), 'if x < 72 then ((List.range (x*x/64*5%16)).foldl (fun r i => (r*3) ^^^ i) 1) % 4294967296 else 0', lambda x: loop(1, x*x//64*5%16) if x < 72 else 0)
f('q_turns', 1, LOOP % (50, 'turns[(x*x)>>5]'), 'if x < 50 then (List.range ((x*x/32)%6)).foldl (fun r i => (r*3) ^^^ i) 1 else 0', lambda x: loop(1, x*x//32%6) if x < 50 else 0)
f('r_scale', 2, 'return x<60?odd[(x*x)>>2]*y:0;', 'if x < 60 then ((7*(x*x/4)+3)%251*y)%4294967296 else 0', lambda x, y: ((7*(x*x//4)+3)%251*y)%M if x < 60 else 0)
f('own_scale', 2, 'return x<45?y-duty[(x*x)>>5]*3u:y;', 'if x < 45 then (y + 4294967296 - (9*(x*x/32)+4)%128*3)%4294967296 else y', lambda x, y: (y - (9*(x*x//32)+4)%128*3) % M if x < 45 else y)
f('own_loop', 1, 'if(x>=50) return 0; u s=1; for(u i=0;i<4;i++){ s=(s*5)^gain[((x*x)>>5)+i]; __asm__ volatile(""); } return s;', 'if x < 50 then (List.range 4).foldl (fun s i => (s*5) ^^^ ((13*(x*x/32+i)+1)%200)) 1 else 0', lambda x: mix(x) if x < 50 else 0)
for n, (ps, body, *_) in F.items(): C += f'u {n}({"u x" if ps == 1 else "u x,u y"}){{{body}}}\n'
C += tab('span', [(7*k + k//256) % 256 for k in range(20000)]) + 'void own_open(b *p, u len){for (u i=0;i<len;i++) p[i]=span[p[i]*70u];}\n'
(O / 'own.c').write_text(C)
(EX / 'own_open.json').write_text(json.dumps({'params': [{'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}], 'returns': 'void'}) + '\n')
(EX / 'own_open.lean').write_text('''import CC2Lean
open CC2Lean
namespace own_open
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [p] => decide (p.length = n.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [p], [q] => q == p.map (fun b => BitVec.ofNat 8 (7*(b.toNat*70) + b.toNat*70/256))
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2]]⟩, by decide⟩
end own_open
''')
for n, (ps, body, post, _) in F.items():
    v = ['x', 'y'][:ps]
    (EX / f'{n}.json').write_text(json.dumps({'params': [{'kind': 'u32'}] * ps, 'returns': 'u32'}) + '\n')
    let = '; '.join(f'let {a} := (s{a}.truncate 32).toNat' for a in v)
    (EX / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{", ".join("_" * ps)}], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [{", ".join("s" + a for a in v)}], [] => {let}; {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{", ".join("1" * ps)}],[]⟩, by decide⟩
end {n}
''')
from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM
from unicorn.arm64_const import *
from elftools.elf.elffile import ELFFile
random.seed(1)
with tempfile.TemporaryDirectory() as t:
    sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', O / 'own.c', '-o', f'{t}/o'], check=True)
    sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', ROOT / 'bench/image.ld', '-e', 'own_open', '-u', 'own_open', f'{t}/o', '-o', EX / 'own_open.elf'], check=True)
    for n, (ps, _, _, m) in F.items():
        e = EX / f'{n}.elf'
        sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', ROOT / 'bench/image.ld', '-e', n, '-u', n, f'{t}/o', '-o', e], check=True)
        uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM); ef = ELFFile(open(e, 'rb')); done = set()
        for s in ef.iter_segments():
            if s['p_type'] != 'PT_LOAD' or not s['p_memsz']: continue
            for p in range(s['p_vaddr'] >> 12, (s['p_vaddr'] + s['p_memsz'] + 4095) >> 12):
                if p not in done: uc.mem_map(p << 12, 4096); done.add(p)
            uc.mem_write(s['p_vaddr'], s.data())
        uc.mem_map(0x7f0000000000, 0x10000)
        for k in range(600):
            a = [random.randrange(80) if k % 3 else random.randrange(M)] + [random.randrange(M)] * (ps - 1)
            uc.reg_write(UC_ARM64_REG_SP, 0x7f0000008000); uc.reg_write(UC_ARM64_REG_LR, 0x7f000000f000)
            uc.reg_write(UC_ARM64_REG_X0, a[0]); uc.reg_write(UC_ARM64_REG_X1, a[-1])
            uc.emu_start(ef['e_entry'], 0x7f000000f000, count=5000)
            assert uc.reg_read(UC_ARM64_REG_W0) == m(*a), (n, a)
print(len(F), 'functions, models agree with the code')
