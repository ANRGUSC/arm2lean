"""Condense the full per-proof audit logs after a clean run of campaign/check.sh."""
from pathlib import Path
import json
from hashlib import sha256

def ledger():
    print("suite\tfunction\tresult\tnative_checker\tlean_sha256")
    for mode,count in [('both',100),('heldout',50)]:
        root=Path('build')/mode
        entries=json.loads((root/'report.json').read_text())
        if len(entries)!=count or len({e['id'] for e in entries})!=count:
            raise ValueError('incomplete or duplicate results')
        for entry in entries:
            name=entry['id']
            text=(root/(name+'.lean')).read_bytes()
            if entry['status']!='proved' or sha256(text).hexdigest()!=entry['sha256']:
                raise ValueError('failed or stale result '+name)
            native='yes' if any('_native' in a for a in entry['axioms']) else 'no'
            print(mode,name,'proved',native,entry['sha256'],sep='\t')

if __name__=='__main__':
    ledger()
