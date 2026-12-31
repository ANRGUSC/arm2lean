"""Seconds of each clock and busy cores. Names of prover functions and numbers only. prof2.py EVENTS CPUFILE VARIANT"""
import sys, collections, statistics, json, pathlib
v0 = sys.argv[3]
# busy cores per attempt, in stretches of 10 s, and the busiest threads
start = None; T = []
for l in pathlib.Path(sys.argv[2]).read_text().split('\n'):
    p = l.split(' ', 3)
    if p[0] == 'start': start = float(p[1]); name = p[2]; T = []
    elif p[0] == 'cpu': T.append((float(p[1]) - start, int(p[2]), json.loads(p[3])))
    elif p[0] == 'end':
        d = float(p[1]) - start
        if d > 3 and T:
            tot = [(t, sum(c.values()), m) for t, m, c in T]; out = []; k = 0
            for i in range(len(tot)):
                if tot[i][0] - tot[k][0] >= 10 or i == len(tot) - 1 and i > k:
                    out.append(f'{(tot[i][1] - tot[k][1]) / max(0.1, tot[i][0] - tot[k][0]):.1f}'); k = i
            th = sorted(T[-1][2].values(), reverse=True)[:5]
            one = sum(b[0] - a[0] for a, b in zip(tot, tot[1:]) if (b[1] - a[1]) < 1.3 * (b[0] - a[0]))
            print(v0, 'attempt', name.split('_', 1)[-1], 'seconds', round(d, 1), 'end', p[2:], 'cpu seconds', round(tot[-1][1], 1), 'seconds with one core', round(one, 1), 'peak', tot[-1][2], 'threads', th)
            print(v0, '  cores per 10 s:', ' '.join(out))
        else: print(v0, 'attempt', name.split('_', 1)[-1], 'seconds', round(d, 1), 'end', p[2:])
f = pathlib.Path(sys.argv[1])
if not f.exists(): sys.exit()
def table(L, what):
    st = collections.defaultdict(list); inc = collections.Counter(); own = collections.Counter(); num = collections.Counter(); one = collections.defaultdict(list)
    first = last = None; main = None
    for p in L:
        tid, n, t = p[0], p[1], int(p[2]); first = first or t; last = t; s = st[tid]
        if p[3] == '1': s.append([n, t, 0]); continue
        if not s: continue
        n0, t0, inner = s.pop(); d = t - t0
        zone = 'leaf' if n == 'leaf' or any(x[0] == 'leaf' for x in s) else 'plan' if n == 'planLoop' or any(x[0] == 'planLoop' for x in s) else 'path'
        own[zone, n] += d - inner; num[zone, n] += 1
        if not any(x[0] == n for x in s): inc[zone, n] += d; one[n].append(d)
        if s: s[-1][2] += d
    if first is None: return
    print(v0, what, 'seconds', round((last - first) / 1e9, 1), 'threads', len(st))
    for z in ('leaf', 'plan', 'path'): print(v0, what, z, 'own total', round(sum(x for k, x in own.items() if k[0] == z and k[1] not in ('wait for path', 'run')) / 1e9, 1))
    for k, x in sorted(own.items(), key=lambda x: -x[1])[:22]: print(f'{v0} {what} {k[0]:5} {k[1]:14} own {x/1e9:7.1f} s  with inner {inc[k]/1e9:7.1f} s  times {num[k]}')
    v = sorted(one['leaf'], reverse=True)
    if v: print(v0, what, 'leaves', len(v), 'seconds largest', [round(x / 1e9, 1) for x in v[:12]], 'median', round(statistics.median(v) / 1e9, 2))
T0 = None; ch = []; subm = []; busy = []; leafs = []
for l in f.read_text(errors='replace').split('\n'):
    p = l.split('|')
    if len(p) != 4 or p[3] in '45': continue
    if p[3] == '2': T0 = int(p[2]); ch = []; subm = []; leafs = []
    if T0 is None: continue
    s = round((int(p[2]) - T0) / 1e9, 1)
    if p[1] == 'chain': ch.append((p[3], s))
    if p[1] == 'submit': subm.append(s)
    if p[1] == 'leaf' and p[3] == '0': leafs.append(s)
print(v0, 'leaf ends', leafs)
print(v0, 'submitted at', subm)
print(v0, 'chain from to', [(a[1], b[1]) for a, b in zip(ch[::2], ch[1::2]) if b[1] - a[1] > 0.3])
om = collections.defaultdict(list); oq = []
for l in f.read_text(errors='replace').split('\n'):
    p = l.split('|')
    if len(p) != 4: continue
    if p[3] == '2': om.clear(); oq = []
    if p[3] == '4': _, s, ok, ms = p[1].split(); om[s, ok].append(int(ms))
    if p[3] == '5': _, h, ok, ms, g = p[1].split(); oq.append((h, ok, int(ms), g))
for k0, x in sorted(om.items()):
    x.sort(reverse=True); print(v0, 'omega stage', k0[0], 'proved' if k0[1] == '1' else 'failed', 'calls', len(x), 'seconds', round(sum(x) / 1000, 1), 'largest ms', x[:8])
if oq:
    seen = {}; rep = 0; n = 0; seeng = {}
    repg = 0; ng = 0
    for h, ok, ms, g in oq:
        if h in seen: rep += ms; n += 1
        seen[h] = 1
        if (g, ok) in seeng: repg += ms; ng += 1
        seeng[g, ok] = 1
    print(v0, 'omega questions', len(oq), 'seconds', round(sum(x[2] for x in oq) / 1000, 1), 'same goal and facts before', n, 'seconds', rep / 1000, 'same goal and result before', ng, 'seconds', repg / 1000)
cur = []; k = 1
for l in f.read_text(errors='replace').split('\n'):
    if l.startswith('done'): print(v0, 'steps splits omegas', l[5:]); continue
    p = l.split('|')
    if len(p) != 4: continue
    if p[1] in ('chain', 'submit') or p[3] in '45': continue
    if p[3] == '2' or (p[1] == 'run' and p[3] == '1'):
        table(cur, f'run{k}'); k += bool(cur); cur = []
        if p[3] == '2': print(v0, p[1])
        else: cur.append(p)
        continue
    cur.append(p)
table(cur, f'run{k}')
