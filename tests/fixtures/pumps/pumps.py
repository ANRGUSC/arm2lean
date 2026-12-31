"""Contracts for pumps.c. `python3 pumps.py OUT` writes them, and builds the ELFs with clang and ld.lld. The ELFs are kept here for tests/test_prove.py."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[2]
MARK = 'g == [0] && 0 < mark.toNat && mark.toNat ≤ 66'
YARD = (['region', 'u32', 'u8'], f'| [count, mark], [g, stones] => {MARK} && stones.length == count.toNat && count.toNat ≤ 300',
        "| [count, mark], [g, stones] => o.ret.toNat == mark.toNat + 5 && g == [mark.setWidth 8] && stones == List.replicate count.toNat 0xF0",
        {'scalars': [2, 4], 'regions': ['00', '0101']}, '[2, 4], [[0], [1, 1]]')
# name: kinds of the parameters after the gauge, precondition and postcondition as match arms, an allowed input for the tool and as a term
CASES = {'pump_season': (['u8'], f'| [mark], [g] => {MARK}', '| [mark], [g] => o.ret.toNat == mark.toNat + 5 && g == [mark.setWidth 8]',
                         {'scalars': [4], 'regions': ['00']}, '[4], [[0]]'),
         'pump_yard': YARD, 'yard_pump': YARD}


def write(out, name):
    kinds, pre, post, _, witness = CASES[name]
    region = {'kind': 'region', 'mode': 'inout'}
    (out / f'{name}.json').write_text(json.dumps({'params': [region] + [region if k == 'region' else {'kind': k} for k in kinds], 'returns': 'u32'}))
    (out / f'{name}.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace {name}
def pre (i : In) : Bool := match i.scalars, i.regions with
  {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{witness}⟩, by decide⟩
end {name}
""")


def build(out, name):
    o = out / f'{name}.o'
    sp.run([os.environ.get('CLANG', '/usr/bin/clang'), '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-fdata-sections', '-mgeneral-regs-only',
            '--target=aarch64-unknown-none-elf', '-c', D / 'pumps.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', ROOT / 'bench/image.ld',
            '-e', name, '-u', name, o, '-o', out / f'{name}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for n in CASES:
        write(out, n)
        build(out, n)
