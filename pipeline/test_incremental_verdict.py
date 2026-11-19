#!/usr/bin/env python3
"""No-output incremental checks retain verdicts, diagnostics and real progress.

Requested output still uses the original serialization path. Exercise both
sort modes, both source dialects, malformed input and late-error precedence.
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
ROOT = HERE.parent
CHECKER = HERE / 'checker.exe'
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '180'))
soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def check(case):
    name, data, flags, code, verdict = case
    with tempfile.TemporaryDirectory(prefix='incremental-verdict-') as directory:
        work = Path(directory)
        source, output = work / 'input.ndjson', work / 'checked.ndjson'
        source.write_bytes(data)
        answers, traces = [], []
        for serialize in (True, False):
            progress = work / ('with-output.jsonl' if serialize else 'status.jsonl')
            env = dict(os.environ, ROCQ4ALL_PROGRESS_FILE=str(progress))
            cmd = [str(CHECKER), *flags, '--incremental', str(source)]
            if serialize:
                cmd.append(str(output))
            run = subprocess.run(cmd, env=env, capture_output=True, timeout=TIMEOUT)
            assert (run.returncode, run.stdout.strip()) == (code, verdict.encode()), (
                name, serialize, run.returncode, run.stdout, run.stderr)
            answers.append((run.returncode, run.stdout, run.stderr))
            traces.append([
                tuple(event.get(key) for key in
                      ('event', 'declaration', 'checked_prefix', 'completed_attempts'))
                for event in (map(json.loads, progress.read_text().splitlines())
                              if progress.exists() else [])])
        assert answers[0] == answers[1], (name, 'verdict/diagnostic difference', answers)
        assert traces[0] == traces[1], (name, 'declaration checking/progress differs')
        if code == 0:
            checked = output.read_bytes()
            assert checked, (name, 'requested output was discarded')
            # Both dialects produce a raw Rocq environment. Replay selected
            # genuine proofs independently through the no-output kernel path.
            if name in ('rocq/add', 'lean/FixFEqNightly'):
                replay = subprocess.run([str(CHECKER), *flags, '--incremental', str(output)],
                                        capture_output=True, timeout=TIMEOUT)
                assert (replay.returncode, replay.stdout.strip()) == (0, b'ACCEPT'), (
                    name, 'raw replay', replay.stdout, replay.stderr)
                assert output.read_bytes() == checked, name
        else:
            assert not output.exists(), (name, 'rejected output published')
    print(f'PASS incremental verdict {name}: {verdict}', flush=True)


cases = []
crafted = HERE / 'fixtures/lean/crafted'
for line in (crafted / 'manifest').read_text().splitlines():
    line = line.split('#', 1)[0].strip()
    if line:
        name, code, verdict = line.split(maxsplit=2)
        cases.append((f'lean/{name}', (crafted / f'{name}.ndjson').read_bytes(), (), int(code), verdict))
for name in ('MutualInductives', 'NestedMutual', 'NightlyStringLiteral',
             'NightlyDecisionFrame', 'FixFEqNightly', 'LeanHintScheduling'):
    data = (ROOT / 'tools/lean-template-import/tests' / f'{name}.ndjson').read_bytes()
    cases.append((f'lean/{name}', data, (), 0, 'ACCEPT'))
    cases.append((f'lean/{name}/late syntax', data + b'\n{broken}\n', (), 2, 'PARSE ERROR'))
# A kernel failure, a resolver refusal and invalid source must not become an
# acceptance merely because no output was requested.
for name in ('unsafe_axiom', 'unexported', 'cyclic'):
    data = (crafted / f'{name}.ndjson').read_bytes()
    cases.append((f'lean/{name}/late syntax', data + b'\n{broken}\n', (), 2, 'PARSE ERROR'))
cases += [('empty', b'', (), 2, 'PARSE ERROR'),
          ('bad dialect', b'{"meta":{"name":"unknown","version":"2"}}\n', (), 2, 'PARSE ERROR')]
with tempfile.TemporaryDirectory(prefix='incremental-verdict-corpus-') as directory:
    corpus = Path(directory)
    subprocess.run([str(HERE / 'export_tests.exe'), str(corpus)], check=True, capture_output=True)
    for line in (corpus / 'manifest').read_text().splitlines():
        name, modes, verdict = line.split()
        flags = tuple('--' + mode for mode in modes.split(','))
        code = {'ACCEPT': 0, 'REJECT': 1, 'PARSE ERROR': 2}[verdict]
        cases.append((f'rocq/{name}', (corpus / f'{name}.ndjson').read_bytes(), flags, code, verdict))
    add = (corpus / 'add.ndjson').read_bytes()
    rows = [json.loads(line) for line in add.splitlines()]
    encode = lambda values: b'\n'.join(json.dumps(row).encode() for row in values) + b'\n'
    empty = [rows[0], {'univs': {'cstrs': [], 'levels': [0]}},
             {'retro': {key: None for key in next(row['retro'] for row in rows if 'retro' in row)}}]
    contradiction = copy.deepcopy(empty)
    contradiction[1]['univs']['cstrs'] = [{'l': 1, 'r': 0, 'type': 'le'}]
    contradiction.insert(1, {'il': 1, 'succ': 0})
    invalid = copy.deepcopy(rows)
    declaration = next(row['rconst'] for row in reversed(invalid)
                       if 'rconst' in row and row['rconst']['body'] is not None)
    declaration['type'] = declaration['body']
    cases += [
        ('rocq/empty environment', encode(empty), ('--prop',), 0, 'ACCEPT'),
        ('rocq/invalid global universes', encode(contradiction), ('--prop',), 1, 'REJECT'),
        ('rocq/kernel rejection', encode(invalid), ('--prop',), 1, 'REJECT'),
        ('rocq/late syntax after universe rejection', encode(contradiction) + b'{broken}\n', ('--prop',), 2, 'PARSE ERROR'),
        ('rocq/late syntax after kernel rejection', encode(invalid) + b'{broken}\n', ('--prop',), 2, 'PARSE ERROR'),
        ('rocq/missing registration header', encode(empty[:2]), ('--prop',), 2, 'PARSE ERROR'),
    ]
    cases.append(('rocq/late syntax', add + b'{broken}\n', ('--prop',), 2, 'PARSE ERROR'))
    cases.append(('rocq/late duplicate header', add + add.splitlines(keepends=True)[0],
                  ('--prop',), 2, 'PARSE ERROR'))
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check, cases))
print(f'PASS incremental verdict ({len(cases)} cases, identical verdicts/diagnostics/progress, requested output and raw replay)')
