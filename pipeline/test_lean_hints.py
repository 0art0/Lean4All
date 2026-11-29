#!/usr/bin/env python3
"""Source hint preservation, checked replay, and original-body validation."""
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile
ROOT = Path(__file__).resolve().parent
CHECKER = ROOT / 'checker.exe'
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '60'))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
SOURCE = ROOT.parent / 'tools/lean-template-import/tests/LeanHintScheduling.ndjson'

def names(rows):
    result = {0: ()}
    for row in rows:
        if 'in' not in row:
            continue
        component = row.get('str', row.get('num'))
        result[row['in']] = (*result[component['pre']], component.get('str', component.get('i')))
    return result

def check(source, output, incremental=False, code=0, lean=True):
    args = [str(CHECKER), '--lean' if lean else '--rocq']
    if incremental:
        args.append('--incremental')
    result = subprocess.run([*args, str(source), str(output)], capture_output=True, timeout=TIMEOUT)
    assert (result.returncode, result.stdout.strip()) == (code, b'ACCEPT' if code == 0 else b'REJECT'), (result.returncode, result.stdout, result.stderr)

rows = [json.loads(line) for line in SOURCE.read_text().splitlines()]
source_names = names(rows)
definitions = {json.dumps(list(source_names[d['name']]), ensure_ascii=False, separators=(',', ':')) + '@0': d
               for row in rows if (d := row.get('def')) is not None}
assert any(d['hints'] == 'abbrev' for d in definitions.values())
assert any(d.get('irreducible', False) for d in definitions.values())
with tempfile.TemporaryDirectory(prefix='lean-hints-') as work:
    work = Path(work)
    outputs = []
    for incremental in (False, True):
        output = work / f'checked-{incremental}'
        check(SOURCE, output, incremental)
        data = [json.loads(line) for line in output.read_text().splitlines()]
        target_names = names(data)
        seen = set()
        for row in data:
            if (c := row.get('rconst')) is None:
                continue
            label = target_names[c['name']][-1]
            if label not in definitions:
                continue
            d = definitions[label]
            hint = d['hints']
            expected = 0 if d.get('irreducible', False) or hint == 'opaque' else 1 if hint == 'abbrev' else hint['regular'] + 1
            assert c.get('height', 0) == expected, (label, c, d)
            assert c.get('abbrev', False) == (hint == 'abbrev'), (label, c, d)
            assert c['body'] is not None, label
            seen.add(label)
        assert set(definitions) <= seen, set(definitions) - seen
        replay = work / f'replayed-{incremental}'
        check(output, replay, lean=False)
        assert replay.read_bytes() == output.read_bytes()
        outputs.append(output.read_bytes())
    assert outputs[0] == outputs[1]
    bad = copy.deepcopy(rows)
    # A scheduling hint must never authorize an incorrectly typed definition.
    value = next(row['ie'] for row in bad if row.get('sort') == 0 and 'ie' in row)
    target = next(d for row in bad if (d := row.get('def')) is not None and source_names[d['name']] == ('LeanHintScheduling', 'short'))
    target['value'] = value
    forged = work / 'forged.ndjson'
    forged.write_text(''.join(json.dumps(row) + '\n' for row in bad))
    for incremental in (False, True):
        check(forged, work / 'invalid', incremental, code=1)
print('PASS Lean reducibility hints (metadata, both readers, exact replay, forged body rejection)', flush=True)
