#!/usr/bin/env python3
"""Public incremental checks, forwarding, refusal priority, and raw replay.

This tests kernel acceptance; it deliberately makes no mutual/string Lean
read-back claim. The crafted corpus keeps the existing expected verdicts.
"""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser()
parser.add_argument('checker', nargs='?', default=str(ROOT / 'pipeline/checker.exe'))
args = parser.parse_args()
CHECKER = str(Path(args.checker).resolve())
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '180'))
DECLS = {'axiom', 'def', 'opaque', 'thm', 'quot', 'inductive'}


def execute(path, output=None, incremental=True):
    cmd = [CHECKER] + (['--incremental'] if incremental else []) + [str(path)]
    if output is not None:
        cmd.append(str(output))
    return subprocess.run(cmd, capture_output=True, timeout=TIMEOUT)


def check(label, data, code, verdict):
    with tempfile.TemporaryDirectory(prefix='incremental-case-') as work:
        source, output = Path(work) / 'input.ndjson', Path(work) / 'checked.ndjson'
        source.write_bytes(data)
        start = time.monotonic()
        result = execute(source, output)
        assert (result.returncode, result.stdout.strip()) == (code, verdict.encode()), (
            label, result.returncode, result.stdout, result.stderr)
        if code == 0:
            assert output.is_file(), label
            replay = execute(output, incremental=False)
            assert (replay.returncode, replay.stdout.strip()) == (0, b'ACCEPT'), (
                label, 'raw replay', replay.stdout, replay.stderr)
        print(f'PASS {label}: {verdict} {time.monotonic() - start:.3f}s', flush=True)


cases = []
crafted = ROOT / 'pipeline/fixtures/lean/crafted'
for line in (crafted / 'manifest').read_text().splitlines():
    line = line.split('#', 1)[0].strip()
    if not line:
        continue
    name, code, verdict = line.split(maxsplit=2)
    cases.append((f'crafted/{name}', (crafted / f'{name}.ndjson').read_bytes(), int(code), verdict))

samples = [
    'tools/lean-template-import/tests/NumeralWrapper.ndjson',
    'tools/lean-template-import/tests/MutualInductives.ndjson',
    'tools/lean-template-import/tests/MutualNonrecursive.ndjson',
    'tools/lean-template-import/tests/MutualBelow.ndjson',
    'tools/lean-template-import/tests/NestedMutual.ndjson',
    'tools/lean-template-import/tests/StringLiterals.ndjson',
    'tools/lean-template-import/tests/SparseBitTest.ndjson',
    'pipeline/fixtures/lean/QuotNoSound.ndjson',
]
for name in samples:
    cases.append((name, (ROOT / name).read_bytes(), 0, 'ACCEPT'))


def encode(rows):
    return ('\n'.join(json.dumps(row, ensure_ascii=False) for row in rows) + '\n').encode()


# Names/levels/expressions are well ordered, declarations deliberately are not.
for name in ['tools/lean-template-import/tests/NumeralWrapper.ndjson',
             'pipeline/fixtures/lean/crafted/imax_mask.ndjson']:
    rows = [json.loads(line) for line in (ROOT / name).read_text().splitlines()]
    declarations = [row for row in rows if DECLS.intersection(row)]
    records = [row for row in rows if not DECLS.intersection(row)]
    cases.append((f'forward references/{Path(name).stem}',
                  encode(records + declarations[::-1]), 0, 'ACCEPT'))

# Both a resolver refusal and an earlier kernel failure must yield to malformed
# later input; no successfully checked prefix may bypass trailing validation.
for name in ['unsafe_axiom', 'unexported', 'cyclic', 'mutual']:
    cases.append((f'late syntax/{name}', (crafted / f'{name}.ndjson').read_bytes() +
                  b'\n{not-json}\n', 2, 'PARSE ERROR'))
# Translation succeeds, but [Type : Type] is refused by the actual kernel.
ill_typed = [json.loads((crafted / 'axiom.ndjson').read_text().splitlines()[0]),
    {'in': 1, 'str': {'pre': 0, 'str': 'badUniverse'}},
    {'il': 1, 'succ': 0}, {'ie': 1, 'sort': 1},
    {'def': {'name': 1, 'levelParams': [], 'type': 1, 'value': 1,
             'hints': 'opaque', 'safety': 'safe', 'all': [1]}}]
cases.extend([
    ('kernel refuses Type : Type', encode(ill_typed), 1, 'REJECT'),
    ('late syntax after kernel failure', encode(ill_typed) + b'{broken}\n', 2, 'PARSE ERROR'),
])
# EOF cannot accept the old prefix while a partially registered package waits.
quotient_prefix = []
for line in (crafted / 'quot_primitives.ndjson').read_text().splitlines():
    record = json.loads(line)
    quotient_prefix.append(record)
    if record.get('quot', {}).get('kind') == 'type':
        break
cases.append(('unfinished quotient package', encode(quotient_prefix), 1, 'REJECT'))

base = (ROOT / samples[0]).read_bytes()
rows = [json.loads(line) for line in base.splitlines()]
first_expr = next(row for row in rows if 'ie' in row)
cases.extend([
    ('late duplicate expression', base + encode([first_expr]), 2, 'PARSE ERROR'),
    ('late metadata', base + encode([rows[0]]), 2, 'PARSE ERROR'),
])

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    futures = [pool.submit(check, *case) for case in cases]
    for future in concurrent.futures.as_completed(futures):
        future.result()
print(f'PASS incremental pipeline ({len(cases)} cases with accepted raw replay)', flush=True)
