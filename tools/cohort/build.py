#!/usr/bin/env python3
"""Build the cohort functions as static linked A64 images: build.py [ID ...]
Compiler flags are those of the frozen kit (kit/check.py). Writes ELFs to the work folder and the manifest (bench/manifest.json for the development side)."""
import json, os, pathlib, re, struct, subprocess as sp, sys, traceback
from common import *

CLANG = os.environ.get('CLANG', '/usr/bin/clang')
LLD = os.environ.get('LLD', '/usr/bin/ld.lld')


class Failed(Exception):
    """The first argument is a general cause for the manifest, the second the messages for the private log."""


def run(cmd, **kw):
    r = sp.run([str(c) for c in cmd], capture_output=True, text=True, **kw)
    if r.returncode:
        raise Failed(f'{pathlib.Path(str(cmd[0])).name} fails', r.stderr + r.stdout)
    return r.stdout


def runtime(target=RUST_TARGET):
    lib = pathlib.Path(run(['rustc', '--print', 'sysroot']).strip()) / 'lib/rustlib' / target / 'lib'
    rl, = lib.glob('libcompiler_builtins-*.rlib')
    return rl


def cflags(f, c, d):
    k, src = cohort() / 'kit', sources()
    rd = run([CLANG, '-print-resource-dir']).strip() + '/include'
    inc = ['-I' + str(d / x[2:] if x.startswith('@/') else (src / f['project'] / x).resolve()) for x in c.get('include', [])]
    return ['-std=gnu11', '-ffreestanding', '-nostdinc', '-isystem', k / 'support/include', '-isystem', rd, '-DNDEBUG',
            *['-D' + x for x in c.get('defines', [])], *inc, '-w']


CFLAGS = ['-Os', '-fno-builtin', '--target=aarch64-unknown-none-elf', '-mgeneral-regs-only']
RFLAGS = ['--edition=2021', '--crate-type=staticlib', '-Cpanic=abort', '-Copt-level=s', '--target', RUST_TARGET, '-Awarnings']


def build(f):
    fid = f['id']
    d, c, out = contract_dir(fid), contract(fid), work() / fid
    out.mkdir(parents=True, exist_ok=True)
    sym, elf = f'cc2lean_{fid}', out / 'image.elf'
    elf.unlink(missing_ok=True)
    if (d / 'shim.rs').exists():
        shim = d / 'shim.rs'
        run(['rustc', *RFLAGS, f'--remap-path-prefix={d}=/contract', shim, '-o', out / 'shim.a'])
        inputs = [out / 'shim.a']
        shown = RFLAGS
    else:
        shim, base = d / 'shim.c', cflags(f, c, d)
        cc = [CLANG, *CFLAGS, *base]
        run([*cc, '-c', shim, '-o', out / 'shim.o'])
        run([*cc, '-c', cohort() / 'kit/support/support.c', '-o', out / 'support.o'])
        inputs = [out / 'shim.o', out / 'support.o', runtime()]
        shown = [*CFLAGS, '-std=gnu11', '-ffreestanding', '-nostdinc', '-DNDEBUG',
                 *['-D' + x for x in c.get('defines', [])], '-w']
    link = [LLD, '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '--error-limit=0', '-T', BENCH / 'image.ld', '-e', sym, '-u', sym, *inputs, '-o', elf]
    r = sp.run([str(x) for x in link], capture_output=True, text=True)
    absent = sorted(set(re.findall(r'undefined symbol: (\S+)', r.stderr)))
    if r.returncode and not absent:
        raise Failed('ld.lld fails', r.stderr)
    if absent:  # operating system calls of functions that the entry may never reach
        run([*link, *[f'--defsym={x}={ABSENT:#x}' for x in absent]])
    entry = struct.unpack_from('<Q', elf.read_bytes(), 24)[0]
    if f'{entry:016x} T {sym}' not in run(['llvm-nm', elf]).split('\n'):
        raise Failed('the function is not in the image')  # the linker would take another entry
    return {'lang': f['lang'], 'project': f['project'], 'source_sha256': f['source_sha256'], 'shim_sha256': sha(shim),
            'contract_sha256': sha(d / 'Contract.lean'), 'samples_sha256': sha(cohort() / 'samples' / f'{fid}.bin'),
            'flags': shown, 'elf_sha256': sha(elf), 'elf_bytes': elf.stat().st_size, 'absent_symbols': absent}


def public(man):
    """The manifest as published: ids, hashes, sizes and general causes, without names of projects, symbols or macros."""
    row = lambda r: {**{k: v for k, v in r.items() if k not in ('project', 'flags', 'absent_symbols')},
                     **({'absent_symbols': len(r['absent_symbols'])} if 'absent_symbols' in r else {})}
    return {**{k: v for k, v in man.items() if k != 'projects'}, 'images': {f: row(r) for f, r in man['images'].items()}}


def main():
    ids = sys.argv[1:]
    man = {'cohort': listing()['cohort'], 'side': side(),
           'tools': {'clang': run([CLANG, '--version']).split('\n')[0], 'lld': run([LLD, '--version']).strip(),
                     'rustc': run(['rustc', '-V']).strip()},
           'flags': {'c': CFLAGS, 'rust': RFLAGS}, 'support_sha256': sha(cohort() / 'kit/support/support.c'), 'layout_sha256': sha(BENCH / 'image.ld'),
           'runtime_sha256': sha(runtime()),
           'projects': {n: {'url': p['url'], 'commit': p['commit']} for n, p in listing()['projects'].items()},
           'images': {}}
    bad = 0
    for f in functions():
        fid = f['id']
        if ids and fid not in ids:
            continue
        try:
            man['images'][fid] = build(f)
        except Exception as e:
            bad += 1
            why = e.args[0] if isinstance(e, Failed) else f'the build script failed ({type(e).__name__})'
            man['images'][fid] = {'error': why}
            log = work() / fid / 'build.log'
            log.parent.mkdir(parents=True, exist_ok=True)
            log.write_text('\n'.join(map(str, e.args)) if isinstance(e, Failed) else traceback.format_exc())
            (log.parent / 'image.elf').unlink(missing_ok=True)
            print(fid, 'FAILED:', why, f'(messages in {log})')
    print(sum('elf_sha256' in x for x in man['images'].values()), 'of', len(man['images']), 'built')
    if not ids or not manifest().exists():
        (work() / f'manifest-{side()}-full.json').write_text(json.dumps(man, indent=1, sort_keys=True) + '\n')  # stays private
        manifest().write_text(json.dumps(public(man), indent=1, sort_keys=True) + '\n')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
