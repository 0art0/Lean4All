#!/usr/bin/env python3
"""Universe telescopes have no fixed size cap; specialization remains on demand."""
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKER = ROOT / 'checker.exe'
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '180'))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
rows = [json.loads(line) for line in
        (ROOT / 'fixtures/lean/crafted/13_universes.ndjson').read_text().splitlines()]
base = rows[:next(i for i, row in enumerate(rows) if row.get('in') == 20)]


def fixture(count):
    result = copy.deepcopy(base)
    result.extend({'in': 20 + i, 'str': {'pre': 0, 'str': f'w{i}'}}
                  for i in range(count))
    name = 20 + count
    result.extend([
        {'in': name, 'str': {'pre': 0, 'str': 'specialized'}},
        {'ie': 3, 'natVal': '1'},
        {'def': {'name': 5, 'levelParams': list(range(20, name)),
                 'type': 1, 'value': 3, 'hints': 'opaque',
                 'safety': 'safe', 'all': [5]}},
        {'ie': 4, 'const': {'name': 5, 'us': [1] * (count - 1) + [0]}},
        {'def': {'name': name, 'levelParams': [], 'type': 1, 'value': 4,
                 'hints': 'opaque', 'safety': 'safe', 'all': [name]}},
    ])
    return result


def encode(data):
    return ''.join(json.dumps(row) + '\n' for row in data)


def run(source, code=0, *flags):
    result = subprocess.run([str(CHECKER), *flags, str(source)],
                            capture_output=True, timeout=TIMEOUT)
    assert (result.returncode, result.stdout.strip()) == (
        code, b'ACCEPT' if code == 0 else b'REJECT'), (
            source.name, flags, result.returncode, result.stdout, result.stderr)
    return result


with tempfile.TemporaryDirectory(prefix='universe-parameters-') as work:
    work = Path(work)
    for count in (13, 65, 128):
        data = fixture(count)
        source = work / f'{count}.ndjson'
        source.write_text(encode(data))
        outputs = []
        for mode in ([], ['--incremental']):
            output = work / f'{count}-{len(mode)}.checked'
            result = subprocess.run([str(CHECKER), '--lean', *mode,
                                     str(source), str(output)],
                                    capture_output=True, timeout=TIMEOUT)
            assert (result.returncode, result.stdout.strip()) == (0, b'ACCEPT'), (
                count, mode, result.returncode, result.stdout, result.stderr)
            run(output, 0, '--rocq')
            outputs.append(output.read_bytes())
            names = {row['str']['str'] for line in output.read_text().splitlines()
                     if 'str' in (row := json.loads(line)) and 'in' in row}
            specializations = {name for name in names if name.startswith('["five"]@')}
            assert specializations == {'["five"]@0', f'["five"]@{1 << (count - 1)}'}, (
                count, specializations)
        assert outputs[0] == outputs[1], count
        back, back2 = work / f'{count}.back', work / f'{count}.back2'
        run(source, 0, '--lean', '--back', str(back))
        run(back, 0, '--lean', '--back', str(back2))
        assert back.read_bytes() == back2.read_bytes(), count
        bad = copy.deepcopy(data)
        next(row['const'] for row in bad if row.get('ie') == 4)['us'].pop()
        source.write_text(encode(bad))
        run(source, 1, '--lean')
        run(source, 1, '--lean', '--incremental')
        bad = copy.deepcopy(data)
        bad[-1]['def']['value'] = 0  # A sort is not a natural-number value.
        source.write_text(encode(bad))
        run(source, 1, '--lean')
        run(source, 1, '--lean', '--incremental')
        print(f'PASS {count} universe parameters: high-bit mask, replay, read-back, arity/body rejection', flush=True)
    source = ROOT.parent / 'tools/lean-template-import/tests/ManyUniverses.ndjson'
    outputs = []
    for mode in ([], ['--incremental']):
        output = work / f'mutual-{len(mode)}.checked'
        result = subprocess.run([str(CHECKER), '--lean', *mode, str(source), str(output)],
                                capture_output=True, timeout=TIMEOUT)
        assert (result.returncode, result.stdout.strip()) == (0, b'ACCEPT'), (
            mode, result.returncode, result.stdout, result.stderr)
        run(output, 0, '--rocq')
        outputs.append(output.read_bytes())
    assert outputs[0] == outputs[1]
    print('PASS genuine mutual universe telescope (13 family / 14 recursor parameters, replay)', flush=True)
print('PASS unbounded universe parameters (13/65/128, exact incremental output, on-demand masks)', flush=True)
