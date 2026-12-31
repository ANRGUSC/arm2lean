#!/usr/bin/env python3
"""ARM2Lean's scorecard row in the format that all four tools share, from the files in evidence/ and nothing else.

    python3 bench/row.py --commit SHA [--side dev] [--out FILE]     default: evidence/cc2lean/arm2lean-a64-<side>.json

A measure without an evidence file is left out and reads "not measured"."""
import argparse, json, os, pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
EVID = pathlib.Path(os.environ.get('ARM2LEAN_EVIDENCE', ROOT / 'evidence'))
LABELS = {'unconditional', 'start-data', 'restricted', 'conditional', 'contradicted', 'unsupported', 'inconclusive'}
FIXED = 'the original code breaks its documentation on an intended input'


def load(p):
    return json.loads(p.read_text()) if p.exists() else None


def main():
    a = argparse.ArgumentParser()
    a.add_argument('--commit', required=True, help='the 40 digits of the commit that was measured')
    a.add_argument('--side', default='dev')
    a.add_argument('--out')
    a = a.parse_args()
    cov, coh, pro = load(ROOT / 'evidence/instruction-coverage.json'), load(EVID / f'cohort-{a.side}.json'), load(EVID / f'proofs-{a.side}.json')
    row = {'scorecard': 1.1, 'scorecard_date': '2026-12-31', 'tool': 'ARM2Lean', 'profile': 'A64', 'side': {'dev': 'development'}.get(a.side, a.side), 'commit': a.commit,
           'command': 'python3 tests/machine/vectors.py; python3 bench/run.py; python3 bench/prove.py',
           'evidence': f'https://github.com/ANRGUSC/arm2lean/blob/{a.commit}/docs/proofs.md',
           'notes': ['The machine code has no floating point: C is built with general registers only and Rust for the softfloat target.']}
    if cov:
        row['forms'] = {'total': cov['forms'], 'modelled': cov['forms'], 'validated': cov['validated']}
    fs = row['functions'] = {}
    for part, keys in ((coh, ('import', 'agree')), (pro, ('label', 'cause', 'any_data', 'start', 'not_start_data'))):
        for f, r in (part or {'functions': {}})['functions'].items():
            fs.setdefault(f, {}).update({k: r[k] for k in keys if k in r})
    for f, r in fs.items():
        if 'label' in r:
            assert r['label'] in LABELS, (f, r['label'])
            r['admitted'] = 200 if r['label'] == 'unconditional' else 0
            r['cause'] = FIXED if r['label'] == 'contradicted' else r.get('cause', '')
    # scorecard v1.1: three separate numbers, never one sum. `admitted` stays 0 for `start-data`: a sample is counted only for a
    # theorem without a premise about the image's data.
    row['classes'] = {'unconditional': sum(r.get('label') == 'unconditional' for r in fs.values()),
                      'start_data': sum(r.get('label') == 'start-data' for r in fs.values()),
                      'contradicted': sum(r.get('label') == 'contradicted' for r in fs.values())}
    out = pathlib.Path(a.out) if a.out else EVID / f'cc2lean/arm2lean-a64-{a.side}.json'
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(row, indent=1, sort_keys=True) + '\n')
    print(out, {k: sum(r.get('label') == k for r in fs.values()) for k in sorted(LABELS)})


if __name__ == '__main__':
    main()
