"""Numbers from a trace: no terms, no goals."""
import re,sys
mem=[tuple(map(int,l.split())) for l in open(sys.argv[2]) if len(l.split())==2]
def mb(t):
    b=0
    for a,m in mem:
        if a>t: break
        b=m
    return b
n=0; t0=None; last=None; lines=[]
for l in open(sys.argv[1],errors='replace'):
    m=re.match(r'(\d{4,}) (pc|value|plan|rounds:?|omega\?|note) ?(\S*)',l)
    if m:
        t=int(m[1]); t0=t0 or t
        k=m[2]; x=m[3]
        if k=='pc': x=hex((int(x))&0xfff) if x.isdigit() else ''
        elif k=='note' or k.startswith('rounds'): x=l.split(' ',2)[2].strip()[:120]
        elif k=='value' : x=x if x.isdigit() else ''
        else: x=''
        lines.append((t,k,x)); continue
    m=re.match(r'(post goal|post:|open:|bounds:|loop \d+: (?:no summary|steps)|plan)',l)
    if m: lines.append((lines[-1][0] if lines else 0,m[1][:9],f'{len(l)} chars'))
out=[]
for i,(t,k,x) in enumerate(lines):
    d=(lines[i+1][0]-t) if i+1<len(lines) else 0
    if k!='pc' or d>150 or i%40==0 or x in('0x108','0x134'): out.append(f'{t-(t0 or 0):8d} ms {mb(t):6d} MB {k} {x} took {d}')
print(len(lines),'lines'); print('\n'.join(out[:900]))
print('mem end', mem[-5:] and [(a-(t0 or 0),m) for a,m in mem[::20]][-60:])
