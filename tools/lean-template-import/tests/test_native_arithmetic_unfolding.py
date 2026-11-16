#!/usr/bin/env python3
"""Lean 4.34.0 alias/projection arithmetic, with false-claim controls.

The genuine fixture's rfl proofs exercise Nat.blt unfolding into Nat.ble,
100-million aliases, both pair fields, successors and surrounding computation.
Accepted imported environments must also pass the ordinary raw checker.
"""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1]).resolve()
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '120'))
BASE = [json.loads(line) for line in (HERE / 'NativeArithmeticUnfolding.ndjson').read_text().splitlines()]
names = {r['in']: r for r in BASE if 'in' in r}
expressions = {r['ie']: r for r in BASE if 'ie' in r}


def name(i):
    if not i:
        return ()
    row = names[i]
    if 'str' in row:
        return name(row['str']['pre']) + (row['str']['str'],)
    return name(row['num']['pre']) + (row['num']['i'],)


def definition(rows, tag, member):
    return next(r[tag] for r in rows if tag in r and
                name(r[tag]['name']) == ('NativeArithmeticUnfolding', member))


def insert_before(rows, declaration, records):
    index = next(i for i, row in enumerate(rows) if any(value is declaration for value in row.values()))
    rows[index:index] = records


def incorrect_boolean(member, claimed):
    rows = copy.deepcopy(BASE)
    declaration = definition(rows, 'thm', member)
    root = copy.deepcopy(expressions[declaration['type']])
    fresh = max(expressions) + 1
    boolean = next(i for i in names if name(i) == ('Bool', 'true' if claimed else 'false'))
    root['ie'] = fresh + 1
    root['app']['arg'] = fresh
    declaration['type'] = fresh + 1
    insert_before(rows, declaration, [
        {'ie': fresh, 'const': {'name': boolean, 'us': []}}, root])
    return rows


def changed_alias():
    rows = copy.deepcopy(BASE)
    declaration = definition(rows, 'def', 'sentinel')
    fresh = max(expressions) + 1
    declaration['value'] = fresh
    insert_before(rows, declaration, [{'ie': fresh, 'natVal': '100000001'}])
    return rows


cases = [
    ('genuine aliases, projections, successors and enclosing computation', BASE, 0),
    ('changed alias contradicts its claimed value', changed_alias(), 1),
    ('false direct comparison', incorrect_boolean('direct_bound', True), 1),
    ('false projected comparison', incorrect_boolean('projected_equality', False), 1),
    ('wrong pair field cannot authorize equality', incorrect_boolean('unequal_fields', True), 1),
]
with tempfile.TemporaryDirectory(prefix='native-arithmetic-unfolding-') as temporary:
    directory = Path(temporary)
    for index, (label, rows, expected) in enumerate(cases):
        source = directory / f'{index}.ndjson'
        output = directory / f'{index}-checked.ndjson'
        source.write_text(''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in rows))
        started = time.monotonic()
        result = subprocess.run([str(CHECKER), '--lean', str(source), str(output)],
                                capture_output=True, text=True, timeout=TIMEOUT)
        assert result.returncode == expected, (label, expected, result.returncode, result.stdout, result.stderr)
        if expected == 0:
            replay = subprocess.run([str(CHECKER), str(output)], capture_output=True,
                                    text=True, timeout=TIMEOUT)
            assert replay.returncode == 0, (label, replay.stdout, replay.stderr)
        print(f'PASS {label} ({time.monotonic() - started:.3f}s)', flush=True)
print(f'all {len(cases)} native arithmetic unfolding checks passed')
