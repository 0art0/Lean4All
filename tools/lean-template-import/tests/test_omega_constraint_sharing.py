#!/usr/bin/env python3
"""Original Omega constraint computations and a false-result negative control."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

checker = Path(sys.argv[1]).resolve()
fixture = Path(__file__).with_name('OmegaConstraintSharing.ndjson')
rows = [json.loads(line) for line in fixture.read_text().splitlines()]
name_map = {0: ()}
for row in rows:
    if 'in' in row:
        node = row.get('str', row.get('num'))
        if node is not None:
            name_map[row['in']] = name_map[node['pre']] + (node.get('str', node.get('i')),)
theorem = next(row['thm'] for row in rows if 'thm' in row
               and name_map[row['thm']['name']] == ('OmegaConstraintSharing', 'rotation'))
expressions = {row['ie']: row for row in rows if 'ie' in row}
next_id = max(expressions)+1
new_rows = []
def change_rhs(index):
    global next_id
    row = copy.deepcopy(expressions[index])
    if row.get('natVal') == '2': row['natVal'] = '3'
    elif 'app' in row:
        row['app']['fn'] = change_rhs(row['app']['fn'])
        row['app']['arg'] = change_rhs(row['app']['arg'])
    else: return index
    old = expressions[index]
    if row == old: return index
    fresh = next_id; next_id += 1; row['ie'] = fresh; new_rows.append(row)
    return fresh
wrong_rhs = change_rhs(expressions[theorem['type']]['app']['arg'])
assert new_rows

for mode in (['--lean'], ['--incremental', '--lean']):
    with tempfile.TemporaryDirectory(prefix='projection-order-') as tmp:
        source, output = Path(tmp)/'input.ndjson', Path(tmp)/'output.ndjson'
        def run(data, expected):
            source.write_text(''.join(json.dumps(row)+'\n' for row in data))
            result = subprocess.run([str(checker), *mode, str(source), str(output)],
                                    capture_output=True, timeout=90)
            assert result.returncode == expected, (mode, expected, result.returncode,
                                                    result.stdout, result.stderr)
        run(rows, 0)
        replay = subprocess.run([str(checker), '--rocq', str(output)],
                                capture_output=True, timeout=90)
        assert replay.returncode == 0, (replay.stdout, replay.stderr)
        bad = copy.deepcopy(rows)
        # Change only the closed payloadControl proof's expected result, using
        # fresh expression rows, so existing dependencies and bodies stay intact.
        fresh_type = next_id
        additions = new_rows + [{'ie': fresh_type, 'app':
            {'fn': expressions[theorem['type']]['app']['fn'], 'arg': wrong_rhs}}]
        for position, row in enumerate(bad):
            if row.get('thm', {}).get('name') == theorem['name']:
                row['thm']['type'] = fresh_type
                bad[position:position] = additions
                break
        run(bad, 1)
        print('PASS original Omega constraints, raw replay and wrong-result rejection:', mode,
              flush=True)
