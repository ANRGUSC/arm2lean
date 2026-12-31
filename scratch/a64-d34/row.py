"""Own examples of agent a64-d34: one line for each run of tools.prove, and the end of its output as a file. NOT FOR MERGING."""
import json, os, pathlib, re, sys
name, out = sys.argv[1], pathlib.Path(sys.argv[2])
text = (out / 'tool.txt').read_text(errors='replace')
last = text.strip().split('\n')[-1]
row = json.loads(last[:last.rindex('}') + 1]) if '}' in last else {}
print(f'example {name}: ' + ', '.join(f'{k} {row[k]}' for k in ('label', 'cause', 'claim', 'callable', 'seconds', 'upgrade_seconds', 'peak_mb', 'check_seconds') if k in row))
for m in re.finditer(r'loops: (\d+) summaries, (\d+) trial runs, at most (\d+) open', text):
    print(f'  loops message: {m.group(1)} summaries, {m.group(2)} trial runs, {m.group(3)} open conditions')
print('  summaries put off:', text.count('is left to a later attempt'))
log = out / 'steps.log'
lines = log.read_text(errors='replace').split('\n') if log.exists() else []
for l in lines:
    if re.match(r'^(with(out)? loop summaries|later loop)', l):
        print('  log: ' + re.sub(r'[^A-Za-z ,]', ' ', l[:70]))
dest = pathlib.Path(os.environ.get('ADHOC_OUT', '/tmp'))
(dest / f'{name}.route.txt').write_text('\n'.join(l[:300] for l in lines if re.match(r'^(with(out)? loop summaries|later loop|loop \d+: no summary|open: )', l)) + '\n')
(dest / f'{name}.txt').write_text('\n'.join(text.split('\n')[-120:])[-40000:])
keep = [l for l in lines if not re.match(r'^\d+ pc ', l)]
(dest / f'{name}.steps.txt').write_text('\n'.join(keep)[-40000:])
