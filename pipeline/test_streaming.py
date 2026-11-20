#!/usr/bin/env python3
"""Differential regression of the fused reader against the retained original
entry point, including failures after resolution has declined/rejected.
Both executables use the same compact runtime, checker and round-trip rules.
"""
import json
from pathlib import Path
import resource
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
resource.setrlimit(resource.RLIMIT_STACK, (-1, -1))
# Use the bounded regression manifest. natVal_100000 is deliberately an
# out-of-stack test there, not an unlimited-stack kernel benchmark.
crafted = HERE / 'fixtures' / 'lean' / 'crafted'
names = [line.split()[0] for line in (crafted / 'manifest').read_text().splitlines()
         if line.strip() and not line.lstrip().startswith('#')]
fixtures = sorted((HERE / 'fixtures' / 'lean').glob('*.ndjson')) + [crafted / (n + '.ndjson') for n in names]
count = 0
with tempfile.TemporaryDirectory(prefix='rocq4all-stream-tests-') as tmp:
    tmp = Path(tmp)
    def compare(label, data, flags=(), in_place=False, timeout=120):
        global count
        source = tmp / 'input.ndjson'
        source.write_bytes(data)
        answers = []
        for name in ('legacy_checker.exe', 'checker.exe'):
            output = source if in_place else tmp / (name + '.output')
            output.unlink(missing_ok=True)
            source.write_bytes(data)
            run = subprocess.run([str(HERE / name), *flags, str(source), str(output)],
                                 capture_output=True, timeout=timeout)
            if in_place:
                assert run.returncode == 0, (label, name, run.stderr)
            assert run.returncode in (0, 1, 2), (label, name, run.returncode, run.stderr)
            answers.append((run.returncode, run.stdout, run.stderr,
                            output.read_bytes() if output.exists() else None))
        assert answers[0] == answers[1], (label, answers)
        count += 1
    for fixture in fixtures:
        data = fixture.read_bytes()
        compare(str(fixture.relative_to(HERE)), data, ('--bisect', '--explain'))
        compare(f'{fixture.name}:late-syntax-error', data + b'{"bad":\n')
        compare(f'{fixture.name}:late-duplicate', data + data.splitlines(keepends=True)[1])
        compare(f'{fixture.name}:late-meta', data + data.splitlines(keepends=True)[0])
    mutual = HERE.parent / 'tools/lean-template-import/tests'
    for name in ('MutualInductives', 'MutualNonrecursive', 'MutualBelow', 'MutualRecursorEquations', 'NestedMutual', 'StringLiterals',
                 'StringLiteralsStress', 'StringRouting', 'SparseBitTest', 'StringCharacterStress', 'CharOfNatBoundaries',
                 'NativeArithmeticUnfolding', 'NightlyStringLiteral', 'NightlyDecisionFrame', 'LeanHintScheduling', 'SameHeadCongruence'):
        data = (mutual / (name + '.ndjson')).read_bytes()
        # Explanation runs the checker again; keep the large genuine string
        # fixture bounded without changing other regression budgets.
        compare('mutual/' + name, data, ('--bisect', '--explain'),
                timeout=300 if name in ('StringLiterals', 'StringLiteralsStress', 'StringCharacterStress') else 120)
        compare('mutual/' + name + ':late-syntax-error', data + b'{"bad":\n')
        compare('mutual/' + name + ':late-duplicate', data + data.splitlines(keepends=True)[1])
        compare('mutual/' + name + ':late-meta', data + data.splitlines(keepends=True)[0])
    unequal = [json.loads(line) for line in (mutual / 'StringLiterals.ndjson').read_bytes().splitlines()]
    next(row for row in unequal if row.get('strVal') == 'Lean')['strVal'] = 'Leam'
    compare('unequal String constructor equation',
            ('\n'.join(json.dumps(row, ensure_ascii=False) for row in unequal) + '\n').encode())
    direct = (HERE / 'fixtures/lean/DirectImport.ndjson').read_bytes()
    compare('in-place checked output', direct, ('--explain',), in_place=True)
    compare('in-place reprint', direct, ('--reprint',), in_place=True)
    compare('CRLF', direct.replace(b'\n', b'\r\n'))
    compare('blank lines', b'\n\t \n' + direct.replace(b'\n', b'\n \t\n'))
    compare('no final newline', direct.rstrip(b'\n'))
    pretty = '\n'.join(json.dumps(json.loads(line), indent=2) for line in direct.splitlines()) + '\n'
    compare('multiline JSON records', pretty.encode())
    compare('empty', b'')
    compare('invalid UTF-8', direct + b'\xff\n')
    compare('embedded NUL', direct + b'\x00\n')
    for fixture in sorted((HERE / 'tests').glob('*.ndjson')):
        if not fixture.name.startswith('bad_'):
            compare(str(fixture.relative_to(HERE)), fixture.read_bytes())
print(f'PASS streaming differential ({count} cases, exact verdict/diagnostic/output equality)')
