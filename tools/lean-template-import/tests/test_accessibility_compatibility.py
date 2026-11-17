#!/usr/bin/env python3
"""Explicit fixF_eq assumption: signature restriction, disclosure and raw replay.

Fixture: Lean 4.34.0, lean4export Init.WF -- WellFounded.fixF_eq.
The opt-in cases check an extended theory, not the original theorem proof.
"""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1]).resolve()
BASE = [json.loads(s) for s in (HERE / 'FixFEq.ndjson').read_text().splitlines()]
TARGET = BASE[-1]['thm']['name']
COUNT = 0
FLAGS = ['--incremental', '--assume-fixF-eq', '--lean']


def run(label, rows, expected, flags=FLAGS, used=True, suffix=b''):
    global COUNT
    with tempfile.TemporaryDirectory(prefix='accessibility-compatibility-') as tmp:
        source, out = Path(tmp) / 'in.ndjson', Path(tmp) / 'out.ndjson'
        source.write_bytes((''.join(json.dumps(r, ensure_ascii=False) + '\n' for r in rows)).encode() + suffix)
        p = subprocess.run([str(CHECKER), *flags, str(source), str(out)],
                           capture_output=True, timeout=int(os.environ.get('R4A_TIMEOUT', '120')))
        assert p.returncode == expected, (label, p.returncode, p.stdout, p.stderr)
        if '--assume-fixF-eq' in flags and expected != 3:
            assert b'original Lean proof is NOT checked' in p.stderr, (label, p.stderr)
        if expected == 0:
            raw = [json.loads(s) for s in out.read_text().splitlines()]
            names = {r['in']: r['str']['str'] for r in raw if 'in' in r and 'str' in r}
            constants = [r['rconst'] for r in raw if 'rconst' in r
                         and names.get(r['rconst']['name'], '').startswith('["WellFounded","fixF_eq"]@')]
            if used:
                assert constants and all(c['body'] is None for c in constants), constants
            replay = subprocess.run([str(CHECKER), '--rocq', str(out)], capture_output=True, timeout=120)
            assert replay.returncode == 0, (label, replay.stdout, replay.stderr)
            wrong_mode = subprocess.run([str(CHECKER), *FLAGS, str(out)], capture_output=True, timeout=120)
            assert wrong_mode.returncode == 2, (label, wrong_mode.stdout, wrong_mode.stderr)
    COUNT += 1
    print('PASS', label, flush=True)


def changed():
    rows = copy.deepcopy(BASE)
    return rows, rows[-1]['thm']


run('original Lean proof is still rejected', BASE, 1, ['--lean'])
run('ordinary incremental proof is still rejected', BASE, 1, ['--incremental', '--lean'])
run('explicit compatibility axiom and raw replay', BASE, 0)
decl_tags = {'def', 'thm', 'axiom', 'inductive', 'opaque', 'quot'}
banks = [r for r in BASE if not decl_tags.intersection(r)]
declarations = [r for r in BASE if decl_tags.intersection(r)]
run('forward theorem/dependency buffering preserves the assumption', banks + list(reversed(declarations)), 0)
run('unrelated input stays unchanged', [json.loads(s) for s in (HERE / 'NumeralWrapper.ndjson').read_text().splitlines()], 0, used=False)
rows, target = changed()
for r in rows:
    for tag in ['lam', 'forallE', 'pi']:
        if tag in r:
            r[tag]['name'] = 0
run('binder names do not change the signature', rows, 0)
rows, target = changed()
for r in rows:
    if r.get('in') in target['levelParams']:
        r['str']['str'] = 'compat_' + r['str']['str']
run('universe parameter renaming', rows, 0)
rows, target = changed()
zero_sort = next(r['ie'] for r in rows if r.get('sort') == 0)
target['type'] = zero_sort
run('forged theorem signature rejected', rows, 1)
# Keep a well-formed equation with the same binders and universe arity, but
# replace its right endpoint by its left endpoint. Only the specified law is assumed.
rows, target = changed()
expressions = {r['ie']: r for r in rows if 'ie' in r}
spine, cursor = [], target['type']
while 'forallE' in expressions[cursor]:
    spine.append(expressions[cursor])
    cursor = expressions[cursor]['forallE']['body']
leaf = copy.deepcopy(expressions[cursor])
leaf['app']['arg'] = expressions[leaf['app']['fn']]['app']['arg']
next_id = max(expressions) + 1
bank = []
def emit_type(record):
    global next_id
    record['ie'] = next_id
    bank.append(record)
    next_id += 1
    return record['ie']
new_type = emit_type(leaf)
for record in reversed(spine):
    record = copy.deepcopy(record)
    record['forallE']['body'] = new_type
    new_type = emit_type(record)
target['type'] = new_type
rows[-1:-1] = bank
run('near-matching reflexive equality is not silently postulated', rows, 1)
rows, target = changed()
target['levelParams'] = []
run('wrong universe arity rejected', rows, 1)
rows, target = changed()
target['value'] = zero_sort
run('the replacement is explicitly an assumption, not proof validation', rows, 0)
rows, target = changed()
target['value'] = max(r.get('ie', -1) for r in rows) + 100
run('missing proof expression still violates input format', rows, 2)
rows, target = changed()
fresh_name = max(r.get('in', 0) for r in rows) + 1
rows.insert(-1, {'in': fresh_name, 'str': {'pre': 0, 'str': 'unrelated_fixF_eq'}})
target['name'] = fresh_name
target['all'] = [fresh_name]
run('unrelated theorem cannot be postulated by this option', rows, 1)
rows, target = changed()
target['type'] = zero_sort
run('late malformed syntax wins over signature rejection', rows, 2, suffix=b'{"broken":\n')
run('late malformed syntax after successful assumption', BASE, 2, suffix=b'{"broken":\n')
run('the option requires explicit incremental mode', BASE, 3, ['--assume-fixF-eq', '--lean'])
run('ordinary read-back diagnostics remain excluded', BASE, 3, FLAGS + ['--explain'])
rows, target = changed()
fresh_name = max(r.get('in', 0) for r in rows) + 1
fresh_expr = max(r.get('ie', -1) for r in rows) + 1
levels = {r['param']: r['il'] for r in rows if 'il' in r and 'param' in r}
rows += [{'in': fresh_name, 'str': {'pre': 0, 'str': 'uses_fixF_eq'}},
         {'ie': fresh_expr, 'const': {'name': TARGET, 'us': [levels[u] for u in target['levelParams']]}}]
use = copy.deepcopy(target)
use.update(name=fresh_name, all=[fresh_name], value=fresh_expr)
rows.append({'thm': use})
run('downstream theorem may use the explicit axiom', rows, 0)
print(f'all {COUNT} accessibility compatibility checks passed', flush=True)
