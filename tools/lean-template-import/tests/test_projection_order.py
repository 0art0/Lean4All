#!/usr/bin/env python3
"""Projection scheduling preserves original payloads and marked-body fallback."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

checker = Path(sys.argv[1]).resolve()
fixture = Path(__file__).with_name('ProjectionOrder.ndjson')
rows = [json.loads(line) for line in fixture.read_text().splitlines()]
name_map = {0: ()}
for row in rows:
    if 'in' in row:
        node = row.get('str', row.get('num'))
        if node is not None:
            name_map[row['in']] = name_map[node['pre']] + (node.get('str', node.get('i')),)
theorem = next(row['thm'] for row in rows if 'thm' in row
               and name_map[row['thm']['name']] == ('ProjectionOrderTests', 'payloadControl'))
ninety_nine = next(row['ie'] for row in rows if row.get('natVal') == '99')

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
        expressions = {row['ie']: row for row in rows if 'ie' in row}
        next_id = max(expressions) + 1
        # Preserve the left application; forge only the last equality argument.
        original = expressions[theorem['type']]
        new_rows = []
        fresh_type = next_id
        new_rows.append({'ie': fresh_type, 'app':
                         {'fn': original['app']['fn'], 'arg': ninety_nine}})
        for position, row in enumerate(bad):
            if row.get('thm', {}).get('name') == theorem['name']:
                row['thm']['type'] = fresh_type
                bad[position:position] = new_rows
                break
        run(bad, 1)
        print('PASS projection wrappers, discarded arguments, marked fallback, payload forgery:', mode,
              flush=True)
