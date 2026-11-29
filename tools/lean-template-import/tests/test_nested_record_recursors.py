#!/usr/bin/env python3
"""Nightly InfoTree-style nested recursors over two Array instantiations."""
import copy
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/checker.exe').resolve()
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '120'))
resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
source = [json.loads(line) for line in (HERE / 'NestedRecordRecursors.ndjson').read_text().splitlines()]
count = 0


def invoke(label, rows, expected=0, dialect='--lean', incremental=False):
    global count
    with tempfile.TemporaryDirectory(prefix='nested-record-recursors-') as directory:
        root = Path(directory)
        inp, out = root / 'input.ndjson', root / 'checked.ndjson'
        inp.write_text(''.join(json.dumps(row, ensure_ascii=False) + '\n' for row in rows))
        flags = [dialect] + (['--incremental'] if incremental else [])
        result = subprocess.run([str(CHECKER), *flags, str(inp), str(out)],
                                capture_output=True, text=True, timeout=TIMEOUT)
        verdict = 'ACCEPT' if expected == 0 else 'REJECT'
        assert result.returncode == expected and result.stdout.strip() == verdict, (
            label, result.returncode, result.stdout, result.stderr)
        checked = None
        if expected == 0:
            checked = [json.loads(line) for line in out.read_text().splitlines()]
            names = {row['in']: row['str']['str'] for row in checked if 'in' in row and 'str' in row}
            recursors = [row['rconst'] for row in checked if 'rconst' in row
                         and 'rec' in names.get(row['rconst']['name'], '')]
            assert recursors and all(row['body'] is not None for row in recursors), label
            replay = root / 'replay.ndjson'
            result = subprocess.run([str(CHECKER), '--rocq', str(out), str(replay)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == 0 and result.stdout.strip() == 'ACCEPT', (
                label, 'raw replay', result.stdout, result.stderr)
            assert replay.read_bytes() == out.read_bytes(), (label, 'noncanonical replay')
        count += 1
        print(f'PASS {label}', flush=True)
        return checked


checked = invoke('nightly InfoTree container pattern, single and mutual', source)
invoke('nightly InfoTree container pattern, incremental', source, incremental=True)
# Scheduling must not depend on the exporter/hashing order of the helper list.
for seed in range(6):
    rows = copy.deepcopy(source)
    rng = random.Random(seed)
    for row in rows:
        if 'inductive' in row:
            recs = row['inductive']['recs']
            if seed == 0:
                recs.reverse()
            else:
                rng.shuffle(recs)
    invoke(f'reordered auxiliary recursors {seed}', rows, incremental=bool(seed % 2))

# A valid wrapper is a closed function. Adding an unused self binder therefore
# preserves its typing, but fixing on its Array major must still be rejected.
names = {row['in']: row['str']['str'] for row in checked if 'in' in row and 'str' in row}
terms = {row['ie']: row for row in checked if 'ie' in row}
invalid = copy.deepcopy(checked)
for position, row in enumerate(invalid):
    if 'rconst' not in row or names.get(row['rconst']['name']) != '["MiniInfoTree","rec_4"]@0':
        continue
    declaration = row['rconst']
    ty, binders = declaration['type'], 0
    while 'forallE' in terms[ty]:
        ty = terms[ty]['forallE']['body']
        binders += 1
    assert binders > 1
    ident = max(terms) + 1
    # Expression IDs are sequential. This otherwise unused wrapper can be
    # emitted last, after the new expression and all of its dependencies.
    invalid.pop(position)
    invalid.append({'ie': ident, 'fix': {'idx': 0, 'defs': [{
        'name': terms[declaration['type']]['forallE']['name'], 'type': declaration['type'],
        'body': declaration['body'], 'rarg': binders - 1}]}})
    declaration['body'] = ident
    invalid.append(row)
    break
else:
    raise AssertionError('missing MiniInfoTree.rec_4 regression target')
invoke('fix on Array remains forbidden', invalid, expected=1, dialect='--rocq')
invoke('fix on Array remains forbidden, incremental', invalid, expected=1,
       dialect='--rocq', incremental=True)

# The two Array recursors have the same constructor but different element types.
# Reusing the other instantiation's rule must not silently typecheck.
wrong_rule = copy.deepcopy(source)
for row in wrong_rule:
    recs = row.get('inductive', {}).get('recs', [])
    if len(recs) == 7:
        # Source order is main, Array Tree, MiniArray Tree, MiniNode Tree,
        # Array (MiniNode Tree), List Tree, List (MiniNode Tree).
        recs[4]['rules'][0]['rhs'] = recs[1]['rules'][0]['rhs']
        break
else:
    raise AssertionError('missing seven-motive recursor group')
invoke('wrong Array element instantiation rejected', wrong_rule, expected=1)
print(f'all {count} nested record recursor checks passed')
