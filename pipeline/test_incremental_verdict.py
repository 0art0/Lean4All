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
             'NightlyDecisionFrame', 'FixFEqNightly', 'LeanHintScheduling',
             'ReflexiveEqualityBinder', 'LocalDefinitionProjection'):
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

# MutualBeta is the second member of a mutual block. Its single constructor
# stores a MutualGamma, so projecting field zero has type Beta -> Gamma.
# The no-output paths build annotation skeletons for the appended definition.
mutual = (ROOT / 'tools/lean-template-import/tests/MutualInductives.ndjson').read_bytes()
with tempfile.TemporaryDirectory(prefix='incremental-mutual-projection-') as directory:
    source = Path(directory) / 'projection.ndjson'
    for structure, expected in ((39, (0, b'ACCEPT')), (40, (1, b'REJECT'))):
        projection = [
            {'in': 54, 'str': {'pre': 0, 'str': 'getGamma'}},
            {'ie': 283, 'forallE': {'binderInfo': 'default', 'body': 173, 'name': 9, 'type': 171}},
            {'ie': 284, 'proj': {'idx': 0, 'struct': 2, 'typeName': structure}},
            {'ie': 285, 'lam': {'binderInfo': 'default', 'body': 284, 'name': 9, 'type': 171}},
            {'def': {'all': [54], 'hints': {'regular': 1}, 'levelParams': [], 'name': 54,
                     'safety': 'safe', 'type': 283, 'value': 285}},
        ]
        source.write_bytes(mutual + b'\n' + encode(projection))
        for mode in (['--incremental'], ['--incremental', '--ln'], ['--template-first']):
            run = subprocess.run([str(CHECKER), '--lean', *mode, str(source)],
                                 capture_output=True, timeout=TIMEOUT)
            assert (run.returncode, run.stdout.strip()) == expected, (mode, structure, run.stderr)
            if expected[0]:
                assert b'projection structure name mismatch' in run.stderr, (mode, run.stderr)
print('PASS memoized mutual-member projection and mismatched-name rejection')

# Run the two phases with progress enabled. A malformed record after a valid
# export must be reported before any kernel declaration is attempted.
with tempfile.TemporaryDirectory(prefix='template-first-') as directory:
    work = Path(directory)
    source, progress = work / 'input.ndjson', work / 'progress.jsonl'
    env = dict(os.environ, ROCQ4ALL_PROGRESS_FILE=str(progress))
    command = [str(CHECKER), '--lean', '--template-first', str(source)]
    source.write_bytes(mutual + b'\n{broken}\n')
    run = subprocess.run(command, env=env, capture_output=True, timeout=TIMEOUT)
    assert (run.returncode, run.stdout.strip()) == (2, b'PARSE ERROR'), run.stderr
    assert not progress.exists(), progress
    source.write_bytes(mutual)
    run = subprocess.run(command, env=env, capture_output=True, timeout=TIMEOUT)
    assert (run.returncode, run.stdout.strip()) == (0, b'ACCEPT'), run.stderr
    assert b'template-first parsed ' in run.stderr, run.stderr
    assert b'template-first translated ' in run.stderr, run.stderr
    assert b'template-first check-finished ' in run.stderr, run.stderr
    events = [json.loads(line) for line in progress.read_text().splitlines()]
    assert events[0]['event'] == 'start' and events[0]['checked_prefix'] == 0, events[0]
    assert events[-1]['event'] == 'checked', events[-1]
    translated = next(line for line in run.stderr.splitlines() if b'template-first translated ' in line)
    count = int(translated.split(b' translated=')[1].split()[0])
    assert events[-1]['checked_prefix'] == events[-1]['completed_attempts'] == count, events[-1]
print('PASS Template-first translation and replay phase boundary')

with tempfile.TemporaryDirectory(prefix='template-first-rocq-') as directory:
    work = Path(directory)
    source, progress = work / 'input.ndjson', work / 'progress.jsonl'
    env = dict(os.environ, ROCQ4ALL_PROGRESS_FILE=str(progress))
    for data, dialect, expected in (
        (add + b'{broken}\n', '--rocq', (2, b'PARSE ERROR')),
        (add, '--lean', (2, b'DECLINED')),
        (mutual, '--rocq', (2, b'DECLINED')),
        (encode(contradiction), '--rocq', (1, b'REJECT')),
        (encode(invalid), '--rocq', (1, b'REJECT')),
        (add, '--rocq', (0, b'ACCEPT')),
        (add, None, (0, b'ACCEPT')),
    ):
        progress.unlink(missing_ok=True)
        source.write_bytes(data)
        flags = [dialect] if dialect else []
        run = subprocess.run([str(CHECKER), '--prop', '--template-first', *flags, str(source)],
                             env=env, capture_output=True, timeout=TIMEOUT)
        assert (run.returncode, run.stdout.strip()) == expected, (expected, run.stdout, run.stderr)
        if expected[0] == 2:
            assert not progress.exists(), progress
        elif expected[0] == 0:
            events = list(map(json.loads, progress.read_text().splitlines()))
            count = sum('rconst' in row or 'rinductive' in row for row in rows)
            assert events[-1]['checked_prefix'] == events[-1]['completed_attempts'] == count, events[-1]
print('PASS Rocq Template-first replay, dialect detection and rejection cases')

# These records exercise the dense scanner and its decoder fallback. The last
# declaration uses the newly indexed expression in its body.
with tempfile.TemporaryDirectory(prefix='template-first-compact-') as directory:
    source = Path(directory) / 'input.ndjson'
    seed = (crafted / '12_universes.ndjson').read_bytes().rstrip() + b'\n'
    four = b'{"const":{"name":3,"us":[]},"ie":4}\n'
    five = b'{"app":{"arg":3,"fn":4},"ie":5}\n'
    define = encode([
        {'in': 32, 'str': {'pre': 0, 'str': 'six'}},
        {'def': {'name': 32, 'levelParams': [], 'type': 1, 'value': 5,
                 'hints': 'opaque', 'safety': 'safe', 'all': [32]}},
    ])
    padding = b' ' * ((16_384 - 8 - len(seed) - len(four)) % 16_384)
    checks = [
        ('dense used application', four + five + define, 0),
        ('split record', four + padding + five + define, 0),
        ('record without newline', four + five.rstrip(), 0),
        ('sparse and large IDs', four + encode([
            {'ie': 1 << 80, 'bvar': 0}, {'ie': 8, 'bvar': 0},
        ]) + five + define, 0),
        ('duplicate', four + five + five, 2),
        ('unknown child', four + b'{"app":{"arg":6,"fn":4},"ie":5}\n', 2),
        ('unknown name', b'{"const":{"name":999,"us":[]},"ie":4}\n', 2),
        ('unknown level', b'{"ie":4,"sort":999}\n', 2),
        ('trailing junk', four + five.rstrip() + b'x\n', 2),
        ('unknown root', four + define, 2),
    ]
    for label, suffix, status in checks:
        source.write_bytes(seed + suffix)
        for mode in ('--incremental', '--template-first'):
            run = subprocess.run([str(CHECKER), '--lean', mode, str(source)],
                                 capture_output=True, timeout=TIMEOUT)
            expected = b'ACCEPT' if status == 0 else b'PARSE ERROR'
            assert (run.returncode, run.stdout.strip()) == (status, expected), (label, mode, run.stderr)
print(f'PASS compact DAG parsing ({len(checks)} differential cases)')
