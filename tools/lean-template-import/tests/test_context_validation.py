#!/usr/bin/env python3
"""Original large-index context, raw replay, and invalid local type control."""
import json, pathlib, resource, subprocess, sys, tempfile
resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
checker = str(pathlib.Path(sys.argv[1]).resolve())
rows = [json.loads(s) for s in pathlib.Path(__file__).with_name('ContextValidation.ndjson').read_text().splitlines()]
names = {0: ''}
for r in rows:
    if 'in' in r:
        node = r.get('str')
        if 'num' in r:
            n = r['num']; names[r['in']] = '.'.join(x for x in (names[n['pre']], str(n['i'])) if x)
        if node:
            names[r['in']] = '.'.join(x for x in (names[node['pre']], node['str']) if x)
family = next(r['def'] for r in rows if 'def' in r and names[r['def']['name']] == 'ContextValidation.family')
nat = next(i for i, n in names.items() if n == 'Nat')
bool_name = next(i for i, n in names.items() if n == 'Bool')
exprs = {r['ie']: r for r in rows if 'ie' in r}
new = []; memo = {}; next_id = max(exprs) + 1

def change(i):
    global next_id
    if i in memo:
        return memo[i]
    r = exprs[i]; out = json.loads(json.dumps(r)); changed = False
    if 'const' in r and r['const']['name'] == nat:
        out['const']['name'] = bool_name; changed = True
    for tag, fields in [('app', ['fn', 'arg']), ('lam', ['body']),
                        ('forallE', ['body']), ('letE', ['value', 'body']), ('proj', ['struct'])]:
        if tag in r:
            for field in fields:
                j = change(r[tag][field]); changed |= j != r[tag][field]; out[tag][field] = j
    if changed:
        out['ie'] = next_id; next_id += 1; new.append(out); memo[i] = out['ie']
    else:
        memo[i] = i
    return memo[i]

bad_value = change(family['value']); assert bad_value != family['value']
held = []; bad = []
for r in rows:
    tag = next((t for t in ['def', 'thm'] if t in r), None)
    if tag and names[r[tag]['name']].startswith('ContextValidation.'):
        out = json.loads(json.dumps(r))
        if r[tag]['name'] == family['name']:
            out[tag]['value'] = bad_value
        held.append(out)
    else:
        bad.append(r)
bad += new + held
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    for flags in [[], ['--incremental']]:
        for data, expected, label in [(rows, 0, 'large index'), (bad, 1, 'invalid local type')]:
            src = d/'input.ndjson'; raw = d/'output.ndjson'
            src.write_text(''.join(json.dumps(r, separators=(',', ':'))+'\n' for r in data))
            p = subprocess.run([checker, *flags, '--lean', str(src), str(raw)], capture_output=True, text=True, timeout=60)
            assert p.returncode == expected, (flags, label, p.returncode, p.stdout, p.stderr)
            if expected == 0:
                p = subprocess.run([checker, '--rocq', str(raw)], capture_output=True, text=True, timeout=60)
                assert p.returncode == 0, (p.stdout, p.stderr)
        print('PASS staged context validation', flags, '(large equality, invalid local type, raw replay)')
