#!/usr/bin/env python3
"""Nightly record-shaped decisions: real literals/arithmetic, forgeries, replay."""
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/checker.exe').resolve()
# The old candidate takes about two minutes on the single-character fixture.
# Keep a separate, generous fast-path regression budget even in longer suites.
TIMEOUT = float(os.environ.get('R4A_NIGHTLY_FRAME_TIMEOUT', '30'))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
TAGS = ('def', 'thm', 'opaque', 'axiom', 'inductive', 'quot')


def load(name):
    return [json.loads(line) for line in (HERE / name).read_text().splitlines()]


def names(rows):
    result = {0: ()}
    for row in rows:
        if 'in' in row:
            node = row.get('str', row.get('num'))
            result[row['in']] = result[node['pre']] + (node.get('str', node.get('i')),)
    return result


def declaration(row):
    return next((row[tag] for tag in TAGS if isinstance(row.get(tag), dict)), None)


def run(label, rows, accepted):
    with tempfile.TemporaryDirectory(prefix='nightly-decision-frame-') as tmp:
        source, checked, replay = (Path(tmp) / f'{n}.ndjson' for n in ('input', 'checked', 'replay'))
        source.write_text(''.join(json.dumps(row, ensure_ascii=False) + '\n' for row in rows))
        for incremental in (False, True):
            started = time.monotonic()
            result = subprocess.run([str(CHECKER), '--lean', *(['--incremental'] if incremental else []),
                                     str(source), str(checked)], capture_output=True, text=True, timeout=TIMEOUT)
            expected = 'ACCEPT' if accepted else 'REJECT'
            assert (result.returncode, result.stdout.strip()) == (0 if accepted else 1, expected), (
                label, incremental, result.returncode, result.stdout, result.stderr)
            if accepted:
                output = [json.loads(line) for line in checked.read_text().splitlines()]
                ns = names(output)
                roots = [row['rconst'] for row in output if 'rconst' in row and
                         (ns.get(row['rconst']['name'], ('',))[-1] == '["LiteralLE","value"]@0' or
                          'NightlyDecisionFrame' in str(ns.get(row['rconst']['name'], ())))]
                assert roots and all(root.get('body') is not None for root in roots), 'missing checked body'
                result = subprocess.run([str(CHECKER), '--rocq', '--incremental', str(checked), str(replay)],
                                        capture_output=True, text=True, timeout=TIMEOUT)
                assert (result.returncode, result.stdout.strip()) == (0, 'ACCEPT'), (label, 'raw replay', result.stderr)
                assert replay.read_bytes() == checked.read_bytes(), 'raw replay changed checked environment'
            print(f'PASS nightly {label} {"incremental" if incremental else "ordinary"}: '
                  f'{time.monotonic() - started:.3f}s including replay', flush=True)


literal = load('NightlyStringLiteral.ndjson')
assert not any(ns == ('instDecidableEqBool',) for ns in names(literal).values()), 'regression gained a legacy helper'
assert [row['strVal'] for row in literal if 'strVal' in row] == ['≤']
run('unchanged ≤', literal, True)
base = load('NightlyDecisionFrame.ndjson')
run('actual division/modulo and zero cases', base, True)
wrong = copy.deepcopy(base)
assert any(row.get('natVal') == '137' for row in wrong)
for row in wrong:
    if row.get('natVal') == '137':
        row['natVal'] = '138'
run('wrong quotient', wrong, False)

# Keep a genuinely well-typed Nat.div which returns zero. It must invalidate
# the nonzero claim, and the true zero claim must use ordinary conversion.
ns = names(base)
exprs = {row['ie']: row for row in base if 'ie' in row}
forged = copy.deepcopy(base)
public = next(row['def'] for row in forged if 'def' in row and ns[row['def']['name']] == ('Nat', 'div'))
extra = []
number = max(exprs) + 1


def emit(tag, data):
    global number
    result = number
    number += 1
    extra.append({'ie': result, tag: data})
    return result


zero = emit('natVal', '0')


def zero_function(typ):
    if 'forallE' not in exprs[typ]:
        return zero
    binder = copy.deepcopy(exprs[typ]['forallE'])
    binder['body'] = zero_function(binder['body'])
    return emit('lam', binder)


public['value'] = zero_function(public['type'])
# Metadata remains backward-referencing; declarations keep their original order.
forged = [row for row in forged if declaration(row) is None] + extra + [row for row in forged if declaration(row) is not None]
forged = [row for row in forged if not (declaration(row) and
          ns.get(declaration(row).get('name'), ())[:1] == ('NightlyDecisionFrame',) and
          ns[declaration(row)['name']] != ('NightlyDecisionFrame', 'quotient'))]
run('forged division cannot certify original nonzero claim', forged, False)
true_claim = copy.deepcopy(forged)
for row in true_claim:
    if row.get('natVal') == '137':
        row['natVal'] = '0'
run('forged zero division has ordinary fallback', true_claim, True)
print('PASS nightly decision regression (5 cases, both readers, accepted raw replay)', flush=True)
