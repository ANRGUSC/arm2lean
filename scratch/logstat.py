"""Numbers from a trace: no terms, no goals."""
import re,sys
mem=[tuple(map(int,l.split())) for l in open(sys.argv[2]) if len(l.split())==2]
def mb(t):
    b=0
    for a,m in mem:
        if a>t: break
        b=m
    return b
def clean(s):
    if s.startswith('number'): return None
    if re.match(r'(arrival|premise of size|conclusion of size|\d+ inputs)',s): return s[:100]
    if s.startswith('condition'): return 'condition '+s.rsplit(':',1)[1].strip()[:12]
    if s.startswith(('proved','not proved')): return s.split(':')[0]+f' ({len(s)} chars)'
    if s.startswith('failed'): return 'failed: '+(' '.join(w for w in ('not solved','table load','step limit','type mismatch','no rule','unknown','heartbeats','not true','open goals') if w in s) or 'other')
    if s.startswith('the way'): return 'the way without them ended'
    return 'other'
n=0; t0=None; last=None; lines=[]
for l in open(sys.argv[1],errors='replace'):
    m=re.match(r'(\d{4,}) (pc|value|plan|rounds:?|omega\?|note) ?(\S*)',l)
    if m:
        t=int(m[1]); t0=t0 or t
        k=m[2]; x=m[3]
        if k=='pc': x=hex((int(x))&0xfff) if x.isdigit() else ''
        elif k=='note' or k.startswith('rounds'): x=clean(l.split(' ',2)[2].strip())
        elif k=='value' : x=x if x.isdigit() else ''
        else: x=''
        if x is None: continue
        lines.append((t,k,x)); continue
    m=re.match(r'(post goal|post:|open:|bounds:|loop \d+: (?:no summary|steps)|plan)',l)
    if m: lines.append((lines[-1][0] if lines else 0,m[1][:9],f'{len(l)} chars'))
out=[]
for i,(t,k,x) in enumerate(lines):
    d=(lines[i+1][0]-t) if i+1<len(lines) else 0
    if k!='pc' or d>150 or i%40==0 or x in('0x108','0x134'): out.append(f'{t-(t0 or 0):8d} ms {mb(t):6d} MB {k} {x} took {d}')
print(len(lines),'lines'); print('\n'.join(out[:900]))
print('mem end', mem[-5:] and [(a-(t0 or 0),m) for a,m in mem[::20]][-60:])
