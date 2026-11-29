#!/usr/bin/env python3
"""Production mutual import and public-checker replay regressions."""
import copy
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/checker.exe').resolve()
ENV = dict(os.environ, OCAMLRUNPARAM='b,l=512M')
COUNT = 0


def run(label, source, expected, verify=None):
    global COUNT
    with tempfile.TemporaryDirectory(prefix='mutual-import-test-') as tmp:
        out = Path(tmp) / 'checked.ndjson'
        if isinstance(source, list):
            source_path = Path(tmp) / 'input.ndjson'
            source_path.write_text(''.join(json.dumps(x, ensure_ascii=False) + '\n' for x in source))
        else:
            source_path = HERE / source
        p = subprocess.run([str(CHECKER), "--lean", str(source_path), str(out)], capture_output=True,
                           text=True, timeout=60, env=ENV)
        if p.returncode != expected:
            raise AssertionError(f'{label}: expected {expected}, got {p.returncode}\n{p.stdout}\n{p.stderr}')
        if expected == 0:
            rows = [json.loads(s) for s in out.read_text().splitlines()]
            if verify:
                verify(rows)
            replay = subprocess.run([str(CHECKER), str(out), str(Path(tmp) / 'replay.ndjson')],
                                    capture_output=True, text=True, timeout=60, env=ENV)
            if replay.returncode:
                raise AssertionError(f'{label}: public raw-environment replay failed: {replay.stderr}')
        COUNT += 1
        print(f'PASS {label}', flush=True)


def verify_counts(expected):
    def verify(rows):
        counts = [len(x['rinductive']['bodies']) for x in rows if 'rinductive' in x]
        fix_sizes = {len(x['fix']['defs']) for x in rows if 'fix' in x}
        for count in expected:
            assert count in counts, (expected, counts)
            assert count in fix_sizes, ('missing native recursor group', count, fix_sizes)
        names = {x['in']: x['str']['str'] for x in rows if 'in' in x and 'str' in x}
        recursors = [x['rconst'] for x in rows if 'rconst' in x
                     and re.search(r'"rec(?:_[0-9]+)?"', names.get(x['rconst']['name'], ''))]
        assert recursors and all(c['body'] is not None for c in recursors), 'temporary recursor signature escaped'
    return verify


run('parameterized and three-family mutual blocks', 'MutualInductives.ndjson', 0, verify_counts([2, 3]))
def verify_nonrecursive(rows):
    verify_counts([2])(rows)
    blocks = [r['rinductive'] for r in rows if 'rinductive' in r and len(r['rinductive']['bodies']) == 2]
    assert blocks and all(b['finite'] == 'finite' for b in blocks), blocks


run('nonrecursive mutual families preserve source metadata', 'MutualNonrecursive.ndjson', 0, verify_nonrecursive)
run('CSLib generated mutual below families', 'MutualBelow.ndjson', 0, verify_counts([2]))
run('open constructor equations with an auxiliary mutual cycle', 'MutualRecursorEquations.ndjson', 0, verify_counts([3]))
run('ordinary singleton/nested input compatibility', 'ProofRecordEta.ndjson', 0)
BASE = [json.loads(s) for s in (HERE / 'MutualInductives.ndjson').read_text().splitlines()]


# A global mutual registry must preserve the current compact-literal path for
# ordinary declarations; the old experimental adapter predates that path.
literal_rows = copy.deepcopy(BASE)
name = max(row.get('in', 0) for row in literal_rows) + 1
expr = max(row.get('ie', 0) for row in literal_rows) + 1
level = max(row.get('il', 0) for row in literal_rows) + 1
for offset, parent, text in [(0, 0, 'Nat'), (1, name, 'zero'),
                             (2, name, 'succ'), (3, 0, 'mutualLargeLiteral')]:
    literal_rows.append({'in': name + offset, 'str': {'pre': parent, 'str': text}})
literal_rows.extend([
    {'il': level, 'succ': 0},
    {'ie': expr, 'sort': level},
    {'ie': expr + 1, 'const': {'name': name, 'us': []}},
    {'ie': expr + 2, 'forallE': {'name': 0, 'type': expr + 1,
                                'body': expr + 1, 'binderInfo': 'default'}},
    {'inductive': {
        'types': [{'name': name, 'levelParams': [], 'type': expr, 'numParams': 0,
                   'numIndices': 0, 'all': [name], 'ctors': [name + 1, name + 2],
                   'numNested': 0, 'isRec': True, 'isUnsafe': False, 'isReflexive': False}],
        'ctors': [{'name': name + i + 1, 'levelParams': [], 'type': expr + i + 1,
                   'induct': name, 'cidx': i, 'numParams': 0, 'numFields': i,
                   'isUnsafe': False} for i in range(2)], 'recs': []}},
    {'ie': expr + 3, 'natVal': str(2**4096 + 17)},
    {'def': {'name': name + 3, 'levelParams': [], 'type': expr + 1,
             'value': expr + 3, 'hints': 'opaque', 'safety': 'safe', 'all': [name + 3]}}
])
run('mutual registry preserves compact 4097-bit literals', literal_rows, 0, verify_counts([2, 3]))


def mutate(label, change, expected=1):
    rows = copy.deepcopy(BASE)
    block = next(x['inductive'] for x in rows if 'inductive' in x and len(x['inductive']['types']) > 1)
    change(block)
    run(label, rows, expected)


mutate('false consistent recursion metadata', lambda b: [t.update(isRec=not t['isRec']) for t in b['types']])
mutate('inconsistent mutual recursion flags', lambda b: b['types'][1].update(isRec=not b['types'][0]['isRec']))
mutate('wrong family inventory', lambda b: b['types'][1].update(all=[b['types'][1]['name']]))
mutate('wrong recursor family inventory', lambda b: b['recs'][0].update(all=[]))
mutate('missing mutual recursor', lambda b: b['recs'].pop())
mutate('wrong motive count', lambda b: b['recs'][0].update(numMotives=1))
mutate('wrong minor count', lambda b: b['recs'][0].update(numMinors=0))
mutate('wrong constructor index', lambda b: b['ctors'][0].update(cidx=37))
mutate('wrong constructor owner', lambda b: b['ctors'][0].update(induct=b['types'][1]['name']))
mutate('wrong constructor field count', lambda b: b['ctors'][0].update(numFields=17))
mutate('wrong rule field count', lambda b: b['recs'][0]['rules'][0].update(nfields=17))
mutate('duplicate rule', lambda b: b['recs'][0]['rules'].append(copy.deepcopy(b['recs'][0]['rules'][0])))
mutate('missing rule', lambda b: b['recs'][0]['rules'].pop())
mutate('unsupported unsafe mutual member', lambda b: b['types'][0].update(isUnsafe=True))
mutate('inconsistent nested mutual metadata', lambda b: b['types'][0].update(numNested=1))
sort_id = next(row['ie'] for row in BASE if 'sort' in row)
mutate('ill-typed mutual recursor body',
       lambda b: b['recs'][0]['rules'][0].update(rhs=sort_id))
# The fused reader must finish syntactic/reference validation even when an
# earlier mutual block has already failed resolution.
invalid = copy.deepcopy(BASE)
block = next(row['inductive'] for row in invalid
             if 'inductive' in row and len(row['inductive']['types']) > 1)
block['types'][1]['all'] = []
invalid.append({})
run('parse error takes priority over a mutual resolution error', invalid, 2)
# Genuine container nesting across two primary families, three auxiliary
# recursors, and open computation equations for both Array and List helpers.
run('polymorphic nested mutual Array/List recursors and open equations',
    'NestedMutual.ndjson', 0, verify_counts([2]))
nested_rows = [json.loads(s) for s in (HERE / 'NestedMutual.ndjson').read_text().splitlines()]


def mutate_nested(label, change):
    rows = copy.deepcopy(nested_rows)
    block = next(x['inductive'] for x in rows if 'inductive' in x and len(x['inductive']['types']) > 1)
    change(block)
    run(label, rows, 1)


mutate_nested('missing nested mutual auxiliary', lambda b: b['recs'].pop())
mutate_nested('inconsistent nested mutual auxiliary counts', lambda b: b['types'][1].update(numNested=0))
mutate_nested('oversized nested mutual count is rejected', lambda b: [t.update(numNested=10**100) for t in b['types']])
mutate_nested('wrong nested mutual motive count', lambda b: b['recs'][0].update(numMotives=2))
mutate_nested('wrong nested mutual total minor count', lambda b: b['recs'][0].update(numMinors=4))
auxiliary_id = next(x['in'] for x in nested_rows if 'str' in x and x['str']['str'] == 'rec_1')


def auxiliary(block):
    return next(r for r in block['recs'] if r['name'] == auxiliary_id)


mutate_nested('wrong container rule arity', lambda b: auxiliary(b)['rules'][0].update(nfields=99))
mutate_nested('duplicate container rule', lambda b: auxiliary(b)['rules'].append(copy.deepcopy(auxiliary(b)['rules'][0])))
nested_sort = next(row['ie'] for row in nested_rows if 'sort' in row)
mutate_nested('ill-typed container recursor body', lambda b: auxiliary(b)['rules'][0].update(rhs=nested_sort))
print(f'all {COUNT} mutual checks passed')
