#!/usr/bin/env python3
"""Original Nat-linear proof: do not unfold multiplication as a getter.

The timeout is a performance regression guard; no declaration is omitted or
replaced in the successful cases. Both readers must check all dependencies.
"""
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

resource.setrlimit(resource.RLIMIT_STACK, (-1, -1))
checker = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/checker.exe').resolve()
fixture = Path(__file__).with_name('NatLinearScheduling.ndjson')

def run(arguments, expected):
    result = subprocess.run([str(checker), *map(str, arguments)],
                            capture_output=True, text=True, timeout=30)
    assert result.returncode == expected, (arguments, result.returncode,
                                           result.stdout, result.stderr)

with tempfile.TemporaryDirectory(prefix='nat-linear-scheduling-') as temp:
    temp = Path(temp)
    rows = [json.loads(line) for line in fixture.read_text().splitlines()]
    assert 'thm' in rows[-1]
    numeral = next(
        row['ie'] for row in rows if str(row.get('natVal')) == '0')
    forged = [dict(row) for row in rows]
    forged[-1] = {'thm': dict(rows[-1]['thm'], value=numeral)}
    bad = temp / 'forged.ndjson'
    bad.write_text(''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in forged))
    for mode in (['--lean'], ['--incremental', '--lean']):
        output = temp / ('incremental.ndjson' if '--incremental' in mode else 'whole.ndjson')
        run([*mode, fixture, output], 0)
        run(['--rocq', output], 0)
        run([*mode, bad], 1)
        print('PASS Nat-linear scheduling:', ' '.join(mode), '(original proofs, raw replay, forged proof rejection)')
