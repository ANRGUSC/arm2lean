"""Optional scalar Rattle2Rust backend. Compile real .rt sources and compare lifted results."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import z3
from arm2lean.elf import Image
from benchmarks.run import TARGETS
from campaign.prove import render, check
from campaign.specs import expression

REV = "f5c9e8aaf16af174416b9028c21040656dbe7c0e"


def backend(repo, source, out, linked=False):
    if linked:
        from campaign import machine
        machine.prepare()
    (out/"report.json").unlink(missing_ok=True)
    # Read only the pinned frontend files from the Git object database.
    with tempfile.TemporaryDirectory() as tmp:
        module = Path(tmp)/'r2r'
        module.mkdir()
        for file in ('__init__','front','rust','semantics'):
            data = subprocess.check_output(['git','-C',repo,'show',f'{REV}:r2r/{file}.py'])
            (module/(file+'.py')).write_bytes(data)
        sys.path.insert(0,tmp)
        try:
            from r2r.front import parse
            from r2r.rust import rust
            from r2r.semantics import symbolic
        finally:
            sys.path.pop(0)
    functions = parse(source.read_text())
    if not functions:
        raise ValueError('empty Rattle input')
    code = rust(functions)
    out.mkdir(parents=True,exist_ok=True)
    (out/'ports.rs').write_text(code)
    host = subprocess.check_output(['rustc','-vV'],text=True).split('host: ')[1].splitlines()[0]
    sysroot = subprocess.check_output(['rustc','--print','sysroot'],text=True).strip()
    linker = Path(sysroot)/'lib/rustlib'/host/'bin/rust-lld'
    flags = ['--sysroot',os.environ['RUST_SYSROOT']] if 'RUST_SYSROOT' in os.environ else []
    images=[]
    for i,target in enumerate(TARGETS):
        obj,elf=out/(target+'.o'),out/(target+'.elf')
        subprocess.run(['rustc',*flags,'--target',target,'--crate-type','lib','--emit=obj','-O',
                        '-Cpanic=abort','-Crelocation-model=static',out/'ports.rs','-o',obj],check=True)
        subprocess.run([linker,'-flavor','gnu','-e','r2r_'+functions[0].name,obj,'-o',elf],check=True)
        if i==0:
            images.append(Image(elf.read_bytes()))
        else:
            from elftools.elf.elffile import ELFFile
            with elf.open('rb') as f:
                rv = ELFFile(f)
                section = rv.get_section_by_name('.text')
                symbols = rv.get_section_by_name('.symtab')
                by_name = {}
                for fn in functions:
                    sym, = symbols.get_symbol_by_name('r2r_'+fn.name)
                    start = sym['st_value']-section['sh_addr']
                    length = sym['st_size']
                    if start<0 or length<=0 or length%4 or start+length>section['sh_size']:
                        raise ValueError('invalid RV32 function bounds')
                    from campaign.linked import mapped
                    code_bytes = section.data()[start:start+length]
                    if mapped(rv, sym['st_value'], length, 5) != code_bytes:
                        raise ValueError("RV32 section differs from executable bytes")
                    by_name[fn.name]=(sym['st_value'],code_bytes)
                images.append(by_name)
    report=[]
    for fn in functions:
        if fn.ret!='u32' or len(fn.args)>3 or any(t!='u32' for t in fn.args.values()):
            raise ValueError('expected up to three u32 arguments and a u32 return')
        checks=[]
        term=symbolic(fn.body,dict(zip(fn.args,z3.BitVecs('x y z',32))),checks)
        if checks:
            solver=z3.Solver()
            solver.add(z3.Not(z3.And(*checks)))
            if solver.check()!=z3.unsat:
                raise ValueError('source has preconditions on arithmetic')
        arm=images[0].extract('r2r_'+fn.name)
        pc,rvcode=images[1][fn.name]
        row=dict(id='rattle_'+fn.name,a64_pc=f'{arm.address:x}',rv32_pc=f'{pc:x}',
                 a64_words=' '.join(f'{w:08x}' for w in arm.words()),
                 rv32_words=' '.join(rvcode[i:i+4][::-1].hex() for i in range(0,len(rvcode),4)))
        if linked:
            row.update(a64_base="0", rv32_base="0", a64_rodata="", rv32_rodata="")
            report.append(machine.check((row, expression(term)),out))
            continue
        src=render(row,expression(term),['a64','rv32'],60)
        report.append(check((row['id'],src,out/(row['id']+'.lean'),180)))
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    if not all(r['status']=='proved' for r in report):
        raise SystemExit(1)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo',type=Path)
    p.add_argument('source',type=Path)
    p.add_argument('--output',type=Path)
    p.add_argument("--linked", action="store_true", help="also prove execution of the raw instructions")
    args=p.parse_args()
    backend(args.repo,args.source,args.output or Path('build/rattle')/args.source.stem,args.linked)
