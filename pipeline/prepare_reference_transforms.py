#!/usr/bin/env python3
"""Keep differential tests tied to the untouched Rocq-extracted transforms."""
from pathlib import Path
import subprocess
import sys
import tempfile


pipeline = Path(__file__).resolve().parent
source = (pipeline / 'extracted/Ast.ml').read_text()
header = source[:source.index('\ntype ')]
definitions = []
for name in ('lift', 'subst', 'closedn'):
    start = source.index('let rec ' + name + ' ')
    end = source.index('\n(**', start)
    definitions.append(source[start:end])
with tempfile.TemporaryDirectory(prefix='rocq4all-reference-transforms-') as directory:
    reference = Path(directory) / 'reference_transforms.ml'
    reference.write_text(header + '\nopen Ast\n' + '\n'.join(definitions))
    # This module gets native constructors, but only Ast itself receives the
    # memoization wrapper. Its recursive algorithms remain unchanged.
    subprocess.run([sys.executable, str(pipeline / 'prepare_term_test.py'),
                    str(reference), sys.argv[1]], check=True)
