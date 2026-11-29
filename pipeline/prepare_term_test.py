#!/usr/bin/env python3
"""Type original test syntax, then apply the native term representation pass."""
from pathlib import Path
import os
import resource
import shutil
import subprocess
import sys
import tempfile


def main():
    source, output = map(lambda x: Path(x).resolve(), sys.argv[1:])
    pipeline = Path(__file__).resolve().parent
    reference = pipeline / '_build/reference_interfaces'
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    with tempfile.TemporaryDirectory(prefix='rocq4all-term-test-') as directory:
        directory = Path(directory)
        target = directory / source.name
        shutil.copyfile(source, target)
        subprocess.run(['ocamlfind', 'ocamlc', '-bin-annot', '-w', '-a',
                        '-I', str(reference), '-package', 'rocq-runtime.kernel,unix,zarith',
                        '-c', target.name], cwd=directory, check=True)
        subprocess.run([str(pipeline / 'cache_term_hashes.exe'),
                        str(pipeline / 'term_hash_helpers.ml.inc'), target.name],
                       cwd=directory, check=True)
        # Atomic replacement prevents an interrupted preparation leaving a
        # partially rewritten source for another native build.
        temporary = output.with_suffix(output.suffix + '.new')
        shutil.copyfile(target, temporary)
        os.replace(temporary, output)


if __name__ == '__main__':
    main()
