#!/usr/bin/env python3
"""Avoid evaluating a huge common getter; preserve noninjective fallback."""
import copy
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
checker = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/checker.exe').resolve()
fixture = Path(__file__).with_name('SameHeadCongruence.ndjson')
rows = [json.loads(line) for line in fixture.read_text().splitlines()]
names = {0: ()}
for row in rows:
    if 'in' in row:
        value = row.get('str', row.get('num'))
        names[row['in']] = names[value['pre']] + (value.get('str', value.get('i')),)
getter = next(row['def'] for row in rows if 'def' in row and
              names[row['def']['name']] == ('SameHeadCongruence', 'Operation', 'apply'))
assert getter['hints'] == 'abbrev'
assert {'binaryArguments', 'localInstance'} <= {
    names[row['thm']['name']][-1] for row in rows if 'thm' in row
}
control = next(row['thm'] for row in rows if 'thm' in row and
               names[row['thm']['name']] == ('SameHeadCongruence', 'payloadControl'))
expressions = {row['ie']: row for row in rows if 'ie' in row}
eight = next(row['ie'] for row in rows if row.get('natVal') == '8')
for mode in (['--lean'], ['--lean', '--incremental']):
    with tempfile.TemporaryDirectory(prefix='same-head-') as temporary:
        directory = Path(temporary)
        output = directory / 'checked.ndjson'
        def run(arguments, expected):
            answer = subprocess.run([str(checker), *map(str, arguments)],
                                    capture_output=True, timeout=30)
            assert answer.returncode == expected, (arguments, answer.returncode,
                                                   answer.stdout, answer.stderr)
        run([*mode, fixture, output], 0)
        checked = [json.loads(line) for line in output.read_bytes().splitlines()]
        output_names = {0: ()}
        for row in checked:
            if 'in' in row:
                value = row.get('str', row.get('num'))
                output_names[row['in']] = output_names[value['pre']] + (value.get('str', value.get('i')),)
        for label in ('shared', 'underBinder', 'motiveTransport', 'differentArguments', 'payloadControl', 'binaryArguments', 'localInstance'):
            expected = json.dumps(['SameHeadCongruence', label], separators=(',', ':')) + '@0'
            declarations = [row['rconst'] for row in checked if 'rconst' in row and
                            output_names[row['rconst']['name']][-1] == expected]
            assert len(declarations) == 1 and declarations[0]['body'] is not None, label
        replay = directory / 'replayed.ndjson'
        run(['--rocq', output, replay], 0)
        assert output.read_bytes() == replay.read_bytes()
        forged = copy.deepcopy(rows)
        fresh = max(expressions) + 1
        new_type = {'ie': fresh, 'app': {'fn': expressions[control['type']]['app']['fn'], 'arg': eight}}
        for index, row in enumerate(forged):
            if row.get('thm', {}).get('name') == control['name']:
                row['thm']['type'] = fresh
                forged[index:index] = [new_type]
                break
        bad = directory / 'forged.ndjson'
        bad.write_text(''.join(json.dumps(row) + '\n' for row in forged))
        run([*mode, bad], 1)
        print('PASS same-head congruence:', ' '.join(mode),
              '(huge getter, motive transport, binder, multiple method arguments, local instance, discarded arguments, exact replay, forgery)',
              flush=True)
