"""Reviewer's own controls and attacks for pull request 14 (scratch, not for merging). Writes C, ELF, contracts; checks each model in unicorn."""
import json, pathlib, random, subprocess as sp, tempfile
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM
from unicorn.arm64_const import *
from elftools.elf.elffile import ELFFile
O = pathlib.Path(__file__).resolve().parent; ROOT = O.parent; EX = O / 'ex'; M = 2**32
def tab(n, v, ty='uint8_t', q='const', sec='.rodata.'):
    return f'static {q} {ty} {n}[{len(v)}] __attribute__((section("{sec}{n}"))) = {{{",".join(map(str, v))}}};\n'
wide = [(k*3 + 1) % 128 for k in range(127)]; hop = [(k*11 + 2) % 29 for k in range(50)]; pay = [(k*k) % 97 for k in range(90)]
turns = [(k*5 + 3) % 14 for k in range(48)]; a = [(k*3) % 40 for k in range(256)]; leaf = [(p + l) % 200 for p in range(40) for l in range(64)]
bada = list(a); bada[201] = 200          # one entry points outside the image
badleaf = list(leaf); badleaf[a[77]*64 + 9] ^= 1                    # one wrong entry, in use
long = [k // 100 for k in range(20000)]; badlong = list(long); badlong[17777] += 1
C = '#include <stdint.h>\ntypedef uint32_t u;\n' + tab('wide', wide, 'uint16_t') + tab('hop', hop) + tab('pay', pay) + tab('turns', turns) + tab('sa', a) + tab('leaf', leaf) \
  + tab('bada', bada) + tab('badleaf', badleaf) + tab('lng', long) + tab('badlng', badlong) + tab('short_', wide[:124]) + tab('rw', long, sec='.data.', q='')
C += '''
u v_mask(u x,u y){return x<63?wide[(x*x+x)>>5]^y:y;}
u v_add(u x,u y){return x<63?wide[(x*x+x)>>5]*9u+y:y;}
u v_chain(u x){return x<55?pay[hop[(x*x)>>6]*3u+1]:0;}
u v_spin(u x){if(x>=70) return 7; u r=x; for(u i=0,n=turns[(x*(71-x))>>5];i<n;i++){ r=(r*7)+i; __asm__ volatile(""); } return r;}
u v_past(u x){return x<64?short_[(x*x)>>5]:0;}
u w_two(u x){return x>>14?5:leaf[sa[x>>6]*64u+(x&63)];}
u w_entry(u x){return x>>14?5:badleaf[sa[x>>6]*64u+(x&63)];}
u w_out(u x){return x>>14?5:leaf[bada[x>>6]*64u+(x&63)];}
u w_long(u x){return x<20000?lng[x]:250;}
u w_longbad(u x){return x<20000?badlng[x]:250;}
u w_off(u x){return x<=20000?lng[x]:250;}
u w_rw(u x){return x<20000?((volatile uint8_t*)rw)[x]:250;}
'''
def spin(x):
    if x >= 70: return 7
    r = x
    for i in range((x*(71-x)//32*5+3) % 14): r = (r*7+i) % M
    return r
two = lambda x: (x//64*3 % 40 + x % 64) % 200 if x < 16384 else 5
TWO = 'if x < 16384 then (x/64*3%40 + x%64)%200 else 5'; LNG = 'if x < 20000 then x/100 else 250'
chain = lambda x: ((x*x//64*11+2) % 29*3+1)**2 % 97 if x < 55 else 0
CH = 'if x < 55 then (((x*x/64*11+2)%29*3+1)*((x*x/64*11+2)%29*3+1))%97 else 0'
W = 'if x < 63 then ((x*x+x)/32*3+1)%128 ^^^ y else y'
SP = 'if x < 70 then (List.range ((x*(71-x)/32*5+3)%14)).foldl (fun r i => (r*7+i)%4294967296) x else 7'
eq = lambda e: 'o.ret.toNat == (' + e + ')'
lng = lambda x: x//100 if x < 20000 else 250
# name: (symbol, params, wanted, contract body, model or None when code and contract differ on purpose)
K = {
 'v_mask': ('v_mask', 2, 'proved', eq(W), lambda x, y: ((x*x+x)//32*3+1) % 128 ^ y if x < 63 else y),
 'v_add': ('v_add', 2, 'proved', eq('if x < 63 then (((x*x+x)/32*3+1)%128*9 + y)%4294967296 else y'), lambda x, y: (((x*x+x)//32*3+1) % 128*9 + y) % M if x < 63 else y),
 'v_chain': ('v_chain', 1, 'proved', eq(CH), chain),
 'v_spin': ('v_spin', 1, 'proved', eq(SP), spin),
 'w_two': ('w_two', 1, 'proved', eq(TWO), two),
 'w_long': ('w_long', 1, 'proved', eq(LNG), lng),
 'v_mask_bad': ('v_mask', 2, 'open', eq(W.replace('*3+1', '*3+(if x = 62 then 2 else 1)')), None),
 'v_past_free': ('v_past', 1, 'open', 'x == 63 || ' + eq('if x < 64 then (x*x/32*3+1)%128 else 0'), None),
 'w_entry': ('w_entry', 1, 'open', eq(TWO), None),
 'w_out_free': ('w_out', 1, 'open', 'x/64 == 201 || ' + eq(TWO), None),
 'w_longbad': ('w_longbad', 1, 'open', eq(LNG), None),
 'w_range': ('w_long', 1, 'open', eq(LNG.replace('< 20000', '≤ 20000')), None),
 'w_off_free': ('w_off', 1, 'open', 'x == 20000 || ' + eq(LNG), None),
 'w_rw': ('w_rw', 1, 'open', eq(LNG), None),
}
(O / 'own.c').write_text(C)
def machine(e):
    uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM); ef = ELFFile(open(e, 'rb')); done = set()
    for s in ef.iter_segments():
        if s['p_type'] != 'PT_LOAD' or not s['p_memsz']: continue
        for p in range(s['p_vaddr'] >> 12, (s['p_vaddr'] + s['p_memsz'] + 4095) >> 12):
            if p not in done: uc.mem_map(p << 12, 4096); done.add(p)
        uc.mem_write(s['p_vaddr'], s.data())
    uc.mem_map(0x7f0000000000, 0x10000)
    def call(*v):
        uc.reg_write(UC_ARM64_REG_SP, 0x7f0000008000); uc.reg_write(UC_ARM64_REG_LR, 0x7f000000f000)
        uc.reg_write(UC_ARM64_REG_X0, v[0]); uc.reg_write(UC_ARM64_REG_X1, v[-1])
        uc.emu_start(ef['e_entry'], 0x7f000000f000, count=9000); return uc.reg_read(UC_ARM64_REG_W0)
    return call
random.seed(5)
with tempfile.TemporaryDirectory() as t:
    sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', O / 'own.c', '-o', f'{t}/o'], check=True)
    for s in sorted({k[0] for k in K.values()}):
        sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', ROOT / 'bench/image.ld', '-e', s, '-u', s, f'{t}/o', '-o', EX / f'{s}.elf'], check=True)
for n, (s, ps, want, post, model) in K.items():
    v = ['x', 'y'][:ps]; let = '; '.join(f'let {c} := (s{c}.truncate 32).toNat' for c in v)
    (EX / f'{n}.json').write_text(json.dumps({'params': [{'kind': 'u32'}] * ps, 'returns': 'u32'}) + '\n')
    (EX / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{", ".join("_" * ps)}], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [{", ".join("s" + c for c in v)}], [] => {let}; {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{", ".join("1" * ps)}],[]⟩, by decide⟩
end {n}
''')
    if model:
        f = machine(EX / f'{s}.elf')
        for x in [*range(80), 16383, 16384, 19999, 20000, M-1, *(random.randrange(20100) for _ in range(500))]:
            y = random.randrange(M); g = (x, y)[:ps]; assert f(*g) == model(*g), (n, g)
f = machine(EX / 'w_entry.elf'); print('w_entry differs at', [x for x in range(16384) if f(x) != two(x)][:3])
f = machine(EX / 'w_longbad.elf'); print('w_longbad differs at', [x for x in range(20000) if f(x) != lng(x)][:3])
(O / 'cases.txt').write_text(''.join(f'{n} {k[0]} {k[2]}\n' for n, k in K.items()))
