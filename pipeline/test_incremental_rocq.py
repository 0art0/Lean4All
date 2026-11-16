#!/usr/bin/env python3
"""Rocq prefix checking agrees with the ordinary public kernel pipeline.

Use the genuine exported corpus, including nonempty global universes,
primitive registrations, nested inductives and negative declarations. Every
accepted output must be byte-identical to the batch output and raw-replay.
"""
import concurrent.futures
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = HERE / 'checker.exe'
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '180'))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def encode(rows):
    return ('\n'.join(json.dumps(row, ensure_ascii=False) for row in rows) + '\n').encode()


def check(case):
    label, data, flags, code, verdict = case
    with tempfile.TemporaryDirectory(prefix='rocq-incremental-case-') as work:
        source = Path(work) / 'input.ndjson'
        source.write_bytes(data)
        answers = []
        for incremental in (False, True):
            output = Path(work) / ('incremental' if incremental else 'ordinary')
            cmd = [str(CHECKER), *flags, *(['--incremental'] if incremental else []), str(source), str(output)]
            result = subprocess.run(cmd, capture_output=True, timeout=TIMEOUT)
            assert (result.returncode, result.stdout.strip()) == (code, verdict.encode()), (
                label, incremental, result.returncode, result.stdout, result.stderr)
            answers.append(output.read_bytes() if output.exists() else None)
            if incremental and code == 0:
                replay = subprocess.run([str(CHECKER), *flags, str(output)],
                                        capture_output=True, timeout=TIMEOUT)
                assert (replay.returncode, replay.stdout.strip()) == (0, b'ACCEPT'), (
                    label, 'raw replay', replay.stdout, replay.stderr)
        assert answers[0] == answers[1], (label, 'checked output differs')
    print(f'PASS Rocq incremental {label}: {verdict}', flush=True)


with tempfile.TemporaryDirectory(prefix='rocq-incremental-corpus-') as directory:
    corpus = Path(directory)
    subprocess.run([str(HERE / 'export_tests.exe'), str(corpus)], check=True, capture_output=True)
    cases = []
    for line in (corpus / 'manifest').read_text().splitlines():
        name, modes, verdict = line.split()
        flags = tuple('--' + mode for mode in modes.split(','))
        # The generator currently emits one sort mode per fixture.
        code = {'ACCEPT': 0, 'REJECT': 1, 'PARSE ERROR': 2}[verdict]
        cases.append((name, (corpus / (name + '.ndjson')).read_bytes(), flags, code, verdict))

    base = (corpus / 'add.ndjson').read_bytes()
    rows = [json.loads(line) for line in base.splitlines()]
    empty = [rows[0], {'univs': {'cstrs': [], 'levels': [0]}},
             {'retro': {key: None for key in next(row['retro'] for row in rows if 'retro' in row)}}]
    contradictory = copy.deepcopy(empty)
    contradictory[1]['univs']['cstrs'] = [{'l': 1, 'r': 0, 'type': 'le'}]
    contradictory.insert(1, {'il': 1, 'succ': 0})
    bad = copy.deepcopy(rows)
    definition = next(row['rconst'] for row in reversed(bad) if 'rconst' in row and row['rconst']['body'] is not None)
    definition['type'] = definition['body']
    first_term = next(row for row in rows if 'ie' in row)
    cases += [
        ('empty environment', encode(empty), ('--prop',), 0, 'ACCEPT'),
        ('contradictory global universes', encode(contradictory), ('--prop',), 1, 'REJECT'),
        ('bad declaration', encode(bad), ('--prop',), 1, 'REJECT'),
        ('late syntax after universe rejection', encode(contradictory) + b'{broken}\n', ('--prop',), 2, 'PARSE ERROR'),
        ('late syntax after kernel rejection', encode(bad) + b'{broken}\n', ('--prop',), 2, 'PARSE ERROR'),
        ('late duplicate expression after rejection', encode(bad + [first_term]), ('--prop',), 2, 'PARSE ERROR'),
        ('late duplicate metadata', base + encode([rows[0]]), ('--prop',), 2, 'PARSE ERROR'),
        ('late duplicate universes', base + encode([rows[1]]), ('--prop',), 2, 'PARSE ERROR'),
        ('late duplicate expression', base + encode([first_term]), ('--prop',), 2, 'PARSE ERROR'),
        ('missing registration header', encode(empty[:2]), ('--prop',), 2, 'PARSE ERROR'),
        ('blank lines', b'\n \t\n' + base.replace(b'\n', b'\n \t\n'), ('--prop',), 0, 'ACCEPT'),
        ('CRLF', base.replace(b'\n', b'\r\n'), ('--prop',), 0, 'ACCEPT'),
        ('no final newline', base.rstrip(b'\n'), ('--prop',), 0, 'ACCEPT'),
        ('empty input', b'', ('--prop',), 2, 'PARSE ERROR'),
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(check, cases):
            pass
print(f'PASS Rocq incremental pipeline ({len(cases)} cases, exact outputs and accepted raw replay)')
