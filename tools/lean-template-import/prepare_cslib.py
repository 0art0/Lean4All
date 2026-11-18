#!/usr/bin/env python3
"""Prepare the pinned downstream CSLib, its local dependencies and exporter."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('--storage', type=Path, help='Store new build outputs, toolchain and cache here')
    parser.add_argument('--cache', action='store_true', help='Restore public downstream artifacts')
    parser.add_argument('--build', action='store_true', help='Validate CSLib and build the exporter library')
    args = parser.parse_args()
    pin = json.loads(Path(__file__).with_name('cslib-source.json').read_text())
    root = args.checkout.resolve()
    env = dict(os.environ)

    def run(command, cwd=None, **kwargs):
        return subprocess.run(command, cwd=cwd, env=env, check=True, **kwargs)

    if not root.exists():
        run(['git', 'clone', '--depth', '1', '--filter=blob:none', '--sparse', pin['repository'], str(root)])
    if not (root / '.git').exists():
        parser.error(f'{root} is not a Git checkout')
    dirty = run(['git', 'status', '--porcelain', '--untracked-files=no'], root, capture_output=True, text=True).stdout
    if dirty:
        parser.error(f'{root} has tracked changes; use a clean checkout')
    origin = run(['git', 'remote', 'get-url', 'origin'], root, capture_output=True, text=True).stdout.strip()
    if origin.removesuffix('.git') != pin['repository'].removesuffix('.git'):
        parser.error(f'{root} has a different origin: {origin}')
    head = run(['git', 'rev-parse', 'HEAD'], root, capture_output=True, text=True).stdout.strip()
    if head != pin['revision']:
        run(['git', 'fetch', '--depth', '1', 'origin', pin['revision']], root)
        run(['git', 'checkout', '--detach', pin['revision']], root)
    run(['git', 'sparse-checkout', 'set', '.meta', '.downstream', *pin['packages']], root)
    if (root / 'lean-toolchain').read_text().strip() != pin['toolchain']:
        parser.error('Pinned revision and toolchain disagree')

    if args.storage:
        storage = args.storage.resolve()
        storage.mkdir(parents=True, exist_ok=True)
        env.setdefault('ELAN_HOME', str(storage / 'elan'))
        env.setdefault('LAKE_CACHE_DIR', str(storage / 'cache'))
        env.setdefault('TMPDIR', str(storage))
        for package in pin['packages']:
            lake_dir = root / package / '.lake'
            lake_dir.mkdir(exist_ok=True)
            build = storage / 'build' / package
            build.mkdir(parents=True, exist_ok=True)
            # Preserve tracked package-overrides.json and existing build outputs.
            if not (lake_dir / 'build').exists() and not (lake_dir / 'build').is_symlink():
                (lake_dir / 'build').symlink_to(build)
    env.update(ELAN_TOOLCHAIN=pin['toolchain'], LAKE_CONFIG=str(root / '.meta/lake-config.toml'),
               LAKE_ARTIFACT_CACHE='1', LAKE_RESTORE_ARTIFACTS='1', LEAN_ABORT_ON_PANIC='1')
    run(['elan', 'toolchain', 'install', pin['toolchain']], root)
    lean = Path(run(['elan', 'which', 'lean'], root,
                    capture_output=True, text=True).stdout.strip())
    env['PATH'] = str(lean.parent) + os.pathsep + env.get('PATH', '')
    lake = str(lean.with_name('lake'))
    if args.cache:
        for package in pin['packages']:
            result = subprocess.run([lake, 'cache', 'get', '--scope', pin['toolchain'] + '/' + package],
                                    cwd=root / package, env=env)
            if result.returncode:
                print(f'Cache unavailable for {package}; the build can produce missing artifacts.', flush=True)
    if args.build:
        run([lake, 'build', '--wfail', '--iofail'], root / pin['subdirectory'])
        run([lake, 'build', 'Export'], root / 'lean4export')
        exporter = (args.storage.resolve() if args.storage else root / '.lake') / 'rocq4all-exporter'
        exporter.mkdir(parents=True, exist_ok=True)
        run([sys.executable, str(Path(__file__).with_name('patch_lean4export_reducibility.py').resolve()),
             str(root / 'lean4export/Export.lean'), str(exporter / 'Export.lean')])
        shutil.copyfile(root / 'lean4export/Main.lean', exporter / 'Main.lean')
        run([str(lean), '-o', 'Export.olean', 'Export.lean'], exporter)
    else:
        exporter = None
    print(json.dumps(dict(pin, checkout=str(root), corpus=str(root / pin['subdirectory']),
                          exporter=str(exporter) if exporter else None), indent=2))


if __name__ == '__main__':
    main()
