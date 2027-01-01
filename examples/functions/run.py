#!/usr/bin/env python3
"""Prove the example functions: run.py [--build] [--write] [NAME ...]

Runs `python3 -m tools.prove` on every ELF in elf/ with its signature and contract, and fails if one is not accepted.
--build compiles src/ again (clang, ld.lld, rustc), --write keeps the generated theorems in generated/."""
import concurrent.futures as cf, json, os, pathlib, shutil, subprocess as sp, sys, tempfile
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[1]
RUST = {'hex_value', 'saturating_sub', 'round_up8', 'bit_length', 'swap_ends'}


OWN_FILE = {'tier_small', 'tier_staged', 'layer_weight', 'ctl_small', 'ctl_mask'}   # one C file each


def build(name, tmp):
    o = tmp / f'{name}.o'
    if name in RUST:
        sp.run(['rustc', '--edition=2021', '--crate-type=lib', '--emit=obj', '-Cpanic=abort', '-Copt-level=s', '--target', 'aarch64-unknown-none-softfloat',
                f'--remap-path-prefix={D}=/examples', D / 'src/small.rs', '-o', o], check=True)
    else:
        sp.run([os.environ.get('CLANG', '/usr/bin/clang'), '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-mgeneral-regs-only',
                '--target=aarch64-unknown-none-elf', '-c', D / f'src/{name if name in OWN_FILE else "small"}.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', ROOT / 'bench/image.ld', '-e', name, '-u', name,
            o, '-o', D / f'elf/{name}.elf'], check=True)


def check(name, tmp):
    out = tmp / name
    r = sp.run([sys.executable, '-m', 'tools.prove', '--elf', D / f'elf/{name}.elf', '--signature', D / f'contracts/{name}.json',
                '--contract', D / f'contracts/{name}.lean', '--name', f'{name}.contract', '--out', out], cwd=ROOT, capture_output=True, text=True)
    return name, r.returncode, (r.stdout + r.stderr).strip(), out


def main():
    names = [a for a in sys.argv[1:] if a[0] != '-'] or sorted(p.stem for p in (D / 'contracts').glob('*.json'))
    bad = 0
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        if '--build' in sys.argv:
            (D / 'elf').mkdir(exist_ok=True)
            for n in names:
                build(n, t)
        with cf.ThreadPoolExecutor(2) as ex:
            for name, rc, text, out in ex.map(lambda n: check(n, t), names):
                bad += rc != 0
                last = text.split('\n')[-1] if text else ''
                row = json.loads(last[:last.rindex('}') + 1]) if '}' in last else {}
                print(name, 'proved' if rc == 0 else 'NOT PROVED', {k: row[k] for k in ('label', 'cause', 'claim', 'axioms', 'callable', 'seconds', 'peak_mb') if k in row} or text, flush=True)
                if '--write' in sys.argv and rc == 0:
                    g = D / f'generated/{name}'
                    g.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(out / 'Proof/Image_meets.lean', g / 'Theorem.lean')
                    shutil.copyfile(out / 'Proof/Image.lean', g / 'Image.lean')
    print(f'{len(names) - bad} of {len(names)} proved')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
