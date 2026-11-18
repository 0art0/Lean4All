#!/usr/bin/env python3
"""Lean irreducibility is a scheduling hint; bodies and conversion remain checked."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1]).resolve()
ROWS = [json.loads(line) for line in (HERE / 'ReducibilityHints.ndjson').read_text().splitlines()]


def run(rows, flags, expected):
    with tempfile.TemporaryDirectory(prefix='reducibility-hints-') as directory:
        source = Path(directory) / 'input.ndjson'
        output = Path(directory) / 'output.ndjson'
        source.write_text(''.join(json.dumps(r, ensure_ascii=False) + '\n' for r in rows))
        p = subprocess.run([str(CHECKER), *flags, str(source), str(output)],
                           capture_output=True, timeout=90)
        assert p.returncode == expected, (flags, expected, p.returncode, p.stdout, p.stderr)
        if expected != 0:
            return []
        replay = subprocess.run([str(CHECKER), '--rocq', str(output)], capture_output=True, timeout=90)
        assert replay.returncode == 0, (replay.stdout, replay.stderr)
        return [json.loads(line) for line in output.read_text().splitlines()]


def raw_constant(rows, name):
    names = {r['in']: r['str']['str'] for r in rows if 'in' in r and 'str' in r}
    return next(r['rconst'] for r in rows if 'rconst' in r
                and names.get(r['rconst']['name']) == '["' + name + '"]@0')


for flags in (['--lean'], ['--incremental', '--lean']):
    raw = run(ROWS, flags, 0)
    hidden = raw_constant(raw, 'hiddenNat')
    ordinary = raw_constant(raw, 'ordinaryNat')
    identity = raw_constant(raw, 'hiddenId')
    assert identity['body'] is not None and identity.get('height', 0) == 0, identity
    assert hidden['body'] is not None and hidden.get('height', 0) == 0, hidden
    assert ordinary['body'] is not None and ordinary['height'] > 0, ordinary
    for flag in (None, False, True):
        changed = copy.deepcopy(ROWS)
        for row in changed:
            if 'def' in row:
                row['def'].pop('irreducible', None)
                if flag is not None:
                    row['def']['irreducible'] = flag
        out = run(changed, flags, 0)
        c = raw_constant(out, 'hiddenNat')
        assert (c.get('height', 0) == 0) == (flag is True), (flag, c)
        assert c['body'] is not None
    # Neither a genuine attribute nor a forged one can justify an invalid proof.
    forged = copy.deepcopy(ROWS)
    theorem = next(r['thm'] for r in reversed(forged) if 'thm' in r)
    numeral = next(r['ie'] for r in forged if r.get('natVal') == '7')
    theorem['value'] = numeral
    run(forged, flags, 1)
    invalid_body = copy.deepcopy(ROWS)
    hidden_id = next(r['in'] for r in invalid_body if r.get('str', {}).get('str') == 'hiddenNat')
    hidden_decl = next(r['def'] for r in invalid_body if r.get('def', {}).get('name') == hidden_id)
    hidden_decl['value'] = next(r['ie'] for r in invalid_body if r.get('sort') == 0)
    run(invalid_body, flags, 1)
    for malformed in ('irreducible', 0, None):
        bad = copy.deepcopy(ROWS)
        next(r['def'] for r in bad if 'def' in r)['irreducible'] = malformed
        run(bad, flags, 2)
    print('PASS irreducibility, retained bodies, fallback unfolding, forged proof and malformed hints:', flags,
          flush=True)

with tempfile.TemporaryDirectory(prefix='reducibility-reprint-') as directory:
    output = Path(directory) / 'reprinted.ndjson'
    p = subprocess.run([str(CHECKER), '--lean', '--reprint',
                        str(HERE / 'ReducibilityHints.ndjson'), str(output)],
                       capture_output=True, timeout=90)
    assert p.returncode == 0, (p.stdout, p.stderr)
    reprinted = [json.loads(line) for line in output.read_text().splitlines()]
    definitions = [r['def'] for r in reprinted if 'def' in r]
    assert sum(d.get('irreducible', False) for d in definitions) == 2
    assert all(d.get('irreducible') is not False for d in definitions)
    print('PASS reprint preserves true attribute and omits default false', flush=True)
