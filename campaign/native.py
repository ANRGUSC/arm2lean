"""Run the original ARM text with a Linux entry point on ARM64 or qemu-user."""
import argparse
from hashlib import sha256
from pathlib import Path
import platform
import struct
import subprocess
from elftools.elf.elffile import ELFFile
from benchmarks.run import vectors
from campaign.images import rebuild, rows

def driver(elf, root):
    with elf.open('rb') as f:
        image = ELFFile(f)
        sections = {}
        for key in ['.text','.rodata']:
            section = image.get_section_by_name(key)
            sections[key] = (section['sh_addr'],section.data())
            (root/(key[1:]+'.bin')).write_bytes(section.data())
    (root/'vectors.bin').write_bytes(b''.join(struct.pack('<III',*v) for v in vectors()))
    (root/'functions.bin').write_bytes(b''.join(struct.pack('<Q',int(r['a64_pc'],16)) for r in rows()))
    src=Path(__file__).resolve().parent
    subprocess.run(['clang','--target=aarch64-linux-gnu','-c',src/'runner.S','-o','runner.o'],cwd=root,check=True)
    subprocess.run(['ld.lld','-static','-T',src/'runner.ld','runner.o','-o','runner'],cwd=root,check=True)
    with (root/'runner').open('rb') as f:
        binary = ELFFile(f)
        for key, target in [('.rodata','.pool'),('.text','.ports')]:
            section = binary.get_section_by_name(target)
            if (section['sh_addr'],section.data()) != sections[key]:
                raise ValueError(f'{target} changed in harness')

def execute(root, qemu):
    if not qemu and platform.machine() != 'aarch64':
        raise RuntimeError('native mode requires aarch64 Linux. Use --qemu on x86.')
    cmd = (['qemu-aarch64'] if qemu else []) + [str(root/'runner')]
    data = subprocess.check_output(cmd, timeout=45)
    if len(data)!=102400:
        raise ValueError('unexpected result buffer')
    for i,row in enumerate(rows()):
        digest = sha256()
        for j,xyz in enumerate(vectors()):
            k = (i*256+j)*4
            digest.update(struct.pack('<III',*xyz)+data[k:k+4])
        if digest.hexdigest()!=row['oracle_sha256']:
            raise ValueError('different return values for '+row['id'])
    print('QEMU' if qemu else 'Native ARM64', '100 functions, 25,600 matching returns')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('diverse',type=Path)
    p.add_argument('--qemu',action='store_true')
    opts=p.parse_args()
    root=Path('build/native')
    arm,_=rebuild(opts.diverse,root)
    driver(arm,root)
    execute(root,opts.qemu)
