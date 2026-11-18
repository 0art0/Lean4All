#!/usr/bin/env python3
"""Check the nightly fixpoint equation as a proof, without compatibility axioms."""
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/checker.exe').resolve()
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '180'))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
BASE = [json.loads(line) for line in (HERE / 'FixFEqNightly.ndjson').read_text().splitlines()]
names = {0: ()}
for row in BASE:
    if 'in' in row:
        c = row.get('str', row.get('num'))
        names[row['in']] = names[c['pre']] + (c.get('str', str(c.get('i'))),)
THEOREM = next(row['thm'] for row in BASE if 'thm' in row and
               names[row['thm']['name']] == ('WellFounded', 'fixF_eq'))
SORT = next(row['ie'] for row in BASE if row.get('sort') == 0)


def check(args, expected):
    result = subprocess.run([str(CHECKER), *args], capture_output=True, timeout=TIMEOUT)
    assert result.returncode == expected, (args, result.returncode, result.stdout, result.stderr)
    if expected < 3:
        assert result.stdout.strip() == (b'ACCEPT' if expected == 0 else b'REJECT'), result.stdout
    return result


def original_proof_retained(path):
    ns, found = {0: ()}, []
    for line in path.read_text().splitlines():
        row = json.loads(line)
        if 'in' in row:
            c = row.get('str', row.get('num'))
            ns[row['in']] = ns[c['pre']] + (c.get('str', str(c.get('i'))),)
        if 'rconst' in row:
            c = row['rconst']
            if any(part.startswith('["WellFounded","fixF_eq"]@') for part in ns[c['name']]):
                found.append(c)
    assert found and all(c['body'] is not None for c in found), found


with tempfile.TemporaryDirectory(prefix='checked-fixpoint-proof-') as directory:
    directory = Path(directory)
    source = directory / 'input.ndjson'
    for mode in ([], ['--incremental']):
        source.write_text(''.join(json.dumps(row) + '\n' for row in BASE))
        output = directory / f'{len(mode)}.checked'
        check(['--lean', *mode, str(source), str(output)], 0)
        original_proof_retained(output)
        check(['--rocq', str(output)], 0)
        print(f'PASS nightly fixF_eq {mode}: original proof and raw replay', flush=True)
        forged = copy.deepcopy(BASE)
        next(row['thm'] for row in forged if 'thm' in row and
             row['thm']['name'] == THEOREM['name'])['value'] = SORT
        source.write_text(''.join(json.dumps(row) + '\n' for row in forged))
        check(['--lean', *mode, str(source)], 1)
        print(f'PASS nightly fixF_eq {mode}: corrupted proof rejected', flush=True)
    for mode in ([], ['--incremental']):
        result = check(['--lean', *mode, '--assume-fixF-eq', str(source)], 3)
        assert b'--assume-fixF-eq' not in result.stderr, result.stderr
print('PASS nightly fixpoint proofs (ordinary/incremental, retained bodies, replay, forgery and removed option)', flush=True)
