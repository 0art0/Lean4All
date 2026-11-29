#!/usr/bin/env python3
"""Reproducible downstream-lean4 exports and resource-limited checker runs."""
import argparse
import contextlib
import datetime
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import uuid

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[1]
IMPORTER = REPOSITORY / 'tools/lean-template-import'
DEFAULT_SOURCE = IMPORTER / 'cslib-source.json'
DECLARATIONS = {'def', 'thm', 'opaque', 'axiom', 'inductive', 'mutual', 'quot'}


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def atomic_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, name = tempfile.mkstemp(prefix='.' + path.name, dir=path.parent)
    try:
        with os.fdopen(fd, 'w') as stream:
            json.dump(data, stream, indent=2)
            stream.write('\n')
        os.replace(name, path)
    finally:
        Path(name).unlink(missing_ok=True)


def git(root, *arguments):
    return subprocess.check_output(['git', '-C', str(root), *arguments], text=True).strip()


def provenance():
    return {'revision': git(REPOSITORY, 'rev-parse', 'HEAD'),
            'dirty': bool(git(REPOSITORY, 'status', '--porcelain'))}


def inventory(path, prefix=None, output=None):
    """Hash all retained bytes, counting source records, not target declarations."""
    h, lines, count, size, metadata = hashlib.sha256(), 0, 0, 0, None
    with Path(path).open('rb') as source:
        for line in source:
            if lines == 0:
                metadata = json.loads(line)['meta']
            # lean4export emits one top-level key per line. Decode only declarations.
            key = line.lstrip().split(b':', 1)[0].strip(b'{ \t\r\n"')
            if key.decode('ascii', errors='replace') in DECLARATIONS:
                row = json.loads(line)
                if DECLARATIONS.intersection(row):
                    count += 1
            if output is not None:
                output.write(line)
            h.update(line)
            lines += 1
            size += len(line)
            if prefix is not None and count == prefix:
                break
    if metadata is None or (prefix is not None and count != prefix):
        raise ValueError('Empty export or requested source prefix exceeds its declaration records')
    return {'sha256': h.hexdigest(), 'bytes': size, 'lines': lines,
            'source_declaration_records': count, 'metadata': metadata}


def prefix_export(source, count, directory):
    if count <= 0:
        raise ValueError('Prefix count must be positive')
    directory.mkdir(parents=True, exist_ok=True)
    destination = directory / 'input.ndjson'
    temporary = directory / 'input.partial'
    try:
        with temporary.open('wb') as stream:
            info = inventory(source, count, stream)
        os.replace(temporary, destination)
    finally:
        temporary.unlink(missing_ok=True)
    info['parent_sha256'] = digest(source)
    atomic_json(destination.with_suffix('.json'), info)
    return destination, info


def limits(memory_gib):
    _, stack_hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (stack_hard, stack_hard))
    ceiling = int(memory_gib * 1024 ** 3)
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        ceiling = min(ceiling, hard)
    resource.setrlimit(resource.RLIMIT_AS, (ceiling, ceiling))


def resident(pid):
    try:
        rows = Path(f'/proc/{pid}/status').read_text().splitlines()
        return {row.split(':')[0]: int(row.split()[1]) for row in rows
                if row.startswith(('VmRSS:', 'VmHWM:'))}
    except (FileNotFoundError, ProcessLookupError, PermissionError):
        return {}


def stop_group(process):
    # The process group belongs to this run even when its leader has exited.
    with contextlib.suppress(ProcessLookupError):
        os.killpg(process.pid, signal.SIGTERM)
    if process.poll() is None:
        try:
            process.wait(timeout=2)
        except subprocess.TimeoutExpired:
            pass
    with contextlib.suppress(ProcessLookupError):
        os.killpg(process.pid, signal.SIGKILL)
    process.wait()


def process_run(command, directory, timeout, memory_gib, cwd=None, env=None,
                verdict=True, stdout_path=None, definition_timeout=None):
    """A declaration deadline resets only at actual declaration boundaries."""
    directory.mkdir(parents=True, exist_ok=True)
    stdout_path = stdout_path or directory / 'stdout.txt'
    stderr_path = directory / 'stderr.txt'
    events_path = directory / 'declarations.jsonl'
    environment = dict(os.environ if env is None else env)
    environment['ROCQ4ALL_PROGRESS_FILE'] = str(events_path.resolve())
    started = time.monotonic()
    timed_out, interrupted, peak, offset, pending, latest = False, False, 0, 0, '', {}
    active, exceeded, timeout_scope, timeout_declaration = None, None, None, None
    process = None

    def read_events():
        nonlocal offset, pending, latest, active, exceeded
        if not events_path.exists():
            return
        with events_path.open(errors='replace') as events:
            events.seek(offset)
            pending += events.read()
            offset = events.tell()
        complete = pending.split('\n')
        pending = complete.pop()
        for line in complete:
            if not line:
                continue
            latest = json.loads(line)
            if latest.get('event') == 'start':
                # Correct for polling delay once, then keep a monotonic deadline.
                age = max(0., time.time() - latest.get('timestamp_unix_seconds', time.time()))
                active = (latest, time.monotonic() - age)
            elif latest.get('event') in ('checked', 'rejected'):
                if (definition_timeout is not None and
                        latest.get('declaration_seconds', 0) > definition_timeout and exceeded is None):
                    exceeded = latest
                active = None

    try:
        with stdout_path.open('wb') as stdout, stderr_path.open('wb') as stderr, \
                (directory / 'progress.jsonl').open('w') as progress:
            process = subprocess.Popen(command, cwd=cwd, env=environment,
                                       stdout=stdout, stderr=stderr, start_new_session=True,
                                       preexec_fn=lambda: limits(memory_gib))
            while True:
                read_events()
                memory = resident(process.pid)
                peak = max(peak, memory.get('VmHWM', 0))
                now = time.monotonic()
                elapsed = now - started
                row = {'seconds': elapsed, 'sampled_memory_kib': memory, **latest}
                progress.write(json.dumps(row) + '\n')
                progress.flush()
                if exceeded is not None or (definition_timeout is not None and active is not None
                                             and now - active[1] >= definition_timeout):
                    timed_out, timeout_scope = True, 'declaration'
                    timeout_declaration = exceeded if exceeded is not None else active[0]
                    stop_group(process)
                    break
                if process.poll() is not None:
                    break
                if timeout is not None and elapsed >= timeout:
                    timed_out, timeout_scope = True, 'global'
                    stop_group(process)
                    break
                print(f'{directory.name}: {elapsed:.1f}s, checked prefix '
                      f'{latest.get("checked_prefix", "unknown")}, '
                      f'{latest.get("event", "starting")}: '
                      f'{latest.get("declaration", "")}', flush=True)
                delay = min(1., definition_timeout / 10) if definition_timeout is not None else 2.
                if timeout is not None:
                    delay = min(delay, max(.001, timeout - elapsed))
                if definition_timeout is not None and active is not None:
                    delay = min(delay, max(.001, definition_timeout - (now - active[1])))
                try:
                    process.wait(timeout=delay)
                except subprocess.TimeoutExpired:
                    pass
    except KeyboardInterrupt:
        interrupted = True
    finally:
        if process is not None:
            stop_group(process)
    # A slow completed event must also count when exit raced the last poll.
    read_events()
    if exceeded is not None and not interrupted:
        timed_out, timeout_scope, timeout_declaration = True, 'declaration', exceeded
    elapsed = time.monotonic() - started
    text = stdout_path.read_text(errors='replace').strip() if verdict else ''
    codes = {(0, 'ACCEPT'): 'ACCEPT', (1, 'REJECT'): 'REJECT',
             (2, 'DECLINED'): 'DECLINED', (2, 'PARSE ERROR'): 'PARSE ERROR'}
    outcome = ('TIMEOUT' if timed_out else codes.get((process.returncode, text), 'ERROR')) \
        if verdict else ('TIMEOUT' if timed_out else 'SUCCESS' if process.returncode == 0 else 'ERROR')
    if interrupted:
        outcome = 'INTERRUPTED'
    result = {'command': command, 'cwd': str(cwd) if cwd else None,
              'verdict': outcome, 'exit': process.returncode, 'timeout': timed_out,
              'timeout_scope': timeout_scope, 'timed_out_declaration': timeout_declaration,
              'global_timeout_seconds': timeout, 'definition_timeout_seconds': definition_timeout,
              'seconds': elapsed, 'memory_limit_gib': memory_gib,
              'sampled_max_process_rss_kib': peak, 'last_declaration_event': latest,
              'stdout': str(stdout_path), 'stderr': str(stderr_path)}
    atomic_json(directory / 'process.json', result)
    return result

def checked_run(source, destination, checker, timeout, memory_gib, replay=False,
                checked_output=False, expected='ACCEPT', input_info=None, definition_timeout=180):
    destination.mkdir(parents=True, exist_ok=False)
    info = input_info or inventory(source)
    output = destination / 'checked.ndjson'
    fields = {'repository': str(REPOSITORY), 'input': str(source.resolve()),
              'output': str(output.resolve())}
    write_output = replay or checked_output
    argv = [arg.format(**fields) for arg in checker['command']
            if write_output or arg != '{output}']
    executable = Path(shutil.which(argv[0]) or argv[0]).resolve(strict=True)
    binary = digest(executable)
    result = process_run(argv, destination, timeout, memory_gib, definition_timeout=definition_timeout)
    result.update(input=str(source.resolve()), input_info=info,
                  checker=checker['name'], executable=str(executable), executable_sha256=binary,
                  runner_source=provenance(), expected=expected)
    if executable == (REPOSITORY / 'pipeline/checker.exe').resolve():
        result['checker_source'] = provenance()
    result['input_unchanged'] = digest(source) == info['sha256']
    result['binary_unchanged'] = digest(executable) == binary
    if result['verdict'] == 'ACCEPT' and write_output:
        if not output.exists():
            result['verdict'] = 'ERROR'
            result['error'] = 'Checker accepted without writing requested output'
        else:
            result['checked_sha256'] = digest(output)
    if result['verdict'] == 'ACCEPT' and replay:
        fields['output'] = str(output.resolve())
        command = checker.get('replay_command')
        if not command:
            raise ValueError('Replay requested but checker has no replay_command')
        replay_result = process_run([arg.format(**fields) for arg in command],
                                    destination / 'replay', timeout, memory_gib, definition_timeout=definition_timeout)
        result['replay'] = replay_result
        result['checked_output_unchanged'] = digest(output) == result['checked_sha256']
    result['passed'] = (result['verdict'] in {'ACCEPT', 'REJECT', 'DECLINED', 'PARSE ERROR'}
                        and result['verdict'] == expected and result['input_unchanged']
                        and result['binary_unchanged'] and
                        ('replay' not in result or (result['replay']['verdict'] == 'ACCEPT'
                                                  and result['checked_output_unchanged'])))
    atomic_json(destination / 'result.json', result)
    return result


def source_pin(path):
    pin = json.loads(Path(path).read_text())
    if len(pin['revision']) != 40 or not all(c in '0123456789abcdef' for c in pin['revision']):
        raise ValueError('Source revision must be an immutable full commit ID')
    return pin


def lean_environment(checkout, pin, exporter):
    if git(checkout, 'rev-parse', 'HEAD') != pin['revision']:
        raise ValueError('Checkout is not the pinned downstream revision; run prepare first')
    if git(checkout, 'status', '--porcelain', '--untracked-files=no'):
        raise ValueError('Downstream checkout has tracked modifications')
    if (checkout / 'lean-toolchain').read_text().strip() != pin['toolchain']:
        raise ValueError('Checkout toolchain differs from pin')
    if not (checkout / pin['subdirectory'] / '.lake/package-overrides.json').exists():
        raise ValueError('Coordinated package overrides are missing')
    env = dict(os.environ, ELAN_TOOLCHAIN=pin['toolchain'],
               LAKE_CONFIG=str(checkout / '.meta/lake-config.toml'),
               LAKE_ARTIFACT_CACHE='1', LAKE_RESTORE_ARTIFACTS='1', LEAN_ABORT_ON_PANIC='1')
    lean = Path(subprocess.check_output(['elan', 'which', 'lean'], cwd=checkout,
                                       env=env, text=True).strip())
    env.setdefault('LEAN_NUM_THREADS', '8')
    env['PATH'] = str(lean.parent) + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = str(exporter) + os.pathsep + env.get('LEAN_PATH', '')
    return str(lean.with_name('lake')), str(lean), env


def exporter_directory(checkout, explicit, pin):
    if explicit:
        return explicit.resolve()
    receipt = checkout / '.lake/rocq4all-arena.json'
    if receipt.exists():
        data = json.loads(receipt.read_text())
        if data.get('source') == pin:
            return Path(data['exporter']).resolve()
    return checkout / '.lake/rocq4all-exporter'


def export_case(checkout, exporter, pin, case, directory, timeout, memory_gib):
    lake, lean, env = lean_environment(checkout, pin, exporter)
    if not (exporter / 'Export.olean').is_file() or not (exporter / 'Main.lean').is_file():
        raise ValueError('Matched patched exporter is missing; run prepare --build first')
    descriptor = {'arena_export_version': 1, 'source': pin, 'module': case['module'],
                  'project': case.get('project', pin['subdirectory']),
                  'declarations': case.get('declarations', []),
                  'exporter_source_sha256': digest(exporter / 'Export.lean'),
                  'exporter_olean_sha256': digest(exporter / 'Export.olean'),
                  'exporter_main_sha256': digest(exporter / 'Main.lean')}
    key = hashlib.sha256(json.dumps(descriptor, sort_keys=True).encode()).hexdigest()
    directory.mkdir(parents=True, exist_ok=True)
    data, metadata = directory / (key + '.ndjson'), directory / (key + '.json')
    with (directory / (key + '.lock')).open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if data.exists() and metadata.exists():
            info = json.loads(metadata.read_text())
            if info.get('descriptor') == descriptor and digest(data) == info['sha256']:
                return data, info
        project = (checkout / descriptor['project']).resolve()
        if not project.is_relative_to(checkout):
            raise ValueError('Project must be inside downstream checkout')
        logs = directory / (key + '.logs') / uuid.uuid4().hex[:12]
        build = process_run([lake, 'build', case['module']], logs / 'build',
                            timeout, memory_gib, cwd=project, env=env, verdict=False)
        if build['verdict'] == 'INTERRUPTED':
            raise KeyboardInterrupt
        if build['verdict'] != 'SUCCESS':
            raise RuntimeError(f'Library build failed: {logs / "build"}')
        temporary = directory / (key + '.partial')
        try:
            command = [lake, 'env', lean, '--run', str(exporter / 'Main.lean'), case['module']]
            if descriptor['declarations']:
                command += ['--', *descriptor['declarations']]
            result = process_run(command, logs / 'export', timeout, memory_gib,
                                 cwd=project, env=env, verdict=False, stdout_path=temporary)
            if result['verdict'] == 'INTERRUPTED':
                raise KeyboardInterrupt
            if result['verdict'] != 'SUCCESS':
                raise RuntimeError(f'Export failed: {logs / "export"}')
            info = inventory(temporary)
            # Ensure the reducibility patch was actually used, rather than another Export.olean.
            with temporary.open('rb') as stream:
                for line in stream:
                    if line.lstrip().startswith(b'{"def":'):
                        if not isinstance(json.loads(line)['def'].get('irreducible'), bool):
                            raise ValueError('Exporter did not preserve irreducibility metadata')
            os.replace(temporary, data)
            result['stdout'] = str(data)
            atomic_json(logs / 'export/process.json', result)
            info.update(descriptor=descriptor, build=build, export=result)
            atomic_json(metadata, info)
        finally:
            temporary.unlink(missing_ok=True)
    return data, info


def default_checker(path):
    return {'name': 'rocq4all', 'command': [str(path), '--lean', '--incremental', '{input}', '{output}'],
            'replay_command': [str(path), '--rocq', '--incremental', '{output}']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    prepare = sub.add_parser('prepare', help='Prepare the coordinated source and patched exporter')
    prepare.add_argument('checkout', type=Path)
    prepare.add_argument('--storage', type=Path)
    prepare.add_argument('--cache', action='store_true')
    prepare.add_argument('--build', action='store_true')
    export = sub.add_parser('export', help='Build and export a pinned module or named closure')
    export.add_argument('--checkout', type=Path, required=True)
    export.add_argument('--exporter', type=Path)
    export.add_argument('--source', type=Path, default=DEFAULT_SOURCE)
    export.add_argument('--module', default='Cslib')
    export.add_argument('--declaration', action='append', default=[])
    export.add_argument('--output', type=Path, required=True)
    run = sub.add_parser('run', help='Check an existing export')
    run.add_argument('input', type=Path)
    run.add_argument('--checker', type=Path, default=REPOSITORY / 'pipeline/checker.exe')
    run.add_argument('--prefix', type=int)
    run.add_argument('--replay', action='store_true')
    run.add_argument('--checked-output', action='store_true')
    suite = sub.add_parser('suite', help='Run module/prefix cases against multiple checker commands')
    suite.add_argument('--config', type=Path, default=HERE / 'suite.json')
    suite.add_argument('--checkout', type=Path, required=True)
    suite.add_argument('--exporter', type=Path)
    suite.add_argument('--case', action='append')
    for item in (export, run, suite):
        item.add_argument('--results', type=Path, required=True)
        item.add_argument('--timeout', type=float, default=None, help='Optional global limit; default: none')
        item.add_argument('--memory-gib', type=float, default=24)
    for item in (run, suite):
        item.add_argument('--definition-timeout', type=float, default=180,
                          help='Seconds per declaration; default: 180')
    args = parser.parse_args()
    if args.action == 'prepare':
        command = [sys.executable, str(IMPORTER / 'prepare_cslib.py'), str(args.checkout)]
        for field in ('cache', 'build'):
            if getattr(args, field):
                command.append('--' + field)
        if args.storage:
            command += ['--storage', str(args.storage)]
        environment = dict(os.environ)
        environment.setdefault('LEAN_NUM_THREADS', '8')
        code = subprocess.call(command, env=environment)
        if code == 0 and args.build:
            exporter = ((args.storage.resolve() if args.storage else args.checkout.resolve() / '.lake')
                        / 'rocq4all-exporter')
            atomic_json(args.checkout / '.lake/rocq4all-arena.json',
                        {'source': source_pin(DEFAULT_SOURCE), 'exporter': str(exporter)})
        return code
    if ((args.timeout is not None and (not math.isfinite(args.timeout) or args.timeout <= 0))
            or not math.isfinite(args.memory_gib) or args.memory_gib <= 0
            or (hasattr(args, 'definition_timeout') and
                (not math.isfinite(args.definition_timeout) or args.definition_timeout <= 0))):
        parser.error('Timeout and memory limit must be finite positive numbers')
    root = args.results.resolve()
    root.mkdir(parents=True, exist_ok=True)
    unique = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ-') + uuid.uuid4().hex[:8]
    if args.action == 'run':
        source = args.input.resolve(strict=True)
        directory = root / unique
        if args.prefix is not None:
            source, info = prefix_export(source, args.prefix, root / (unique + '-prefix'))
        else:
            info = inventory(source)
            receipt = source.with_suffix('.json')
            if receipt.exists():
                previous = json.loads(receipt.read_text())
                if previous.get('sha256') == info['sha256']:
                    for field in ('descriptor', 'export_provenance'):
                        if field in previous:
                            info[field] = previous[field]
        result = checked_run(source, directory, default_checker(args.checker.resolve()),
                             args.timeout, args.memory_gib, args.replay, args.checked_output, input_info=info,
                             definition_timeout=args.definition_timeout)
        print(json.dumps({'result': str(directory / 'result.json'), 'verdict': result['verdict'],
                          'last_declaration_event': result['last_declaration_event']}), flush=True)
        return 0 if result['passed'] else 1
    if args.action == 'export':
        pin = source_pin(args.source)
        checkout = args.checkout.resolve()
        exporter = exporter_directory(checkout, args.exporter, pin)
        source, info = export_case(checkout, exporter, pin,
                                   {'module': args.module, 'declarations': args.declaration},
                                   root / 'exports', args.timeout, args.memory_gib)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        if os.path.lexists(args.output) or os.path.lexists(args.output.with_suffix('.json')):
            raise ValueError('Refusing to overwrite an existing export')
        args.output.symlink_to(source)
        atomic_json(args.output.with_suffix('.json'), info)
        print(json.dumps({'export': str(args.output), 'info': info}, indent=2))
        return 0
    config = json.loads(args.config.read_text())
    if config.get('version') != 1:
        raise ValueError('Unsupported suite version')
    if not config.get('checkers') or not isinstance(config['checkers'], list):
        raise ValueError('Suite must have at least one checker')
    if len({c['name'] for c in config['checkers']}) != len(config['checkers']):
        raise ValueError('Checker names must be unique')
    pin_path = (args.config.parent / config.get('source', '../lean-template-import/cslib-source.json')).resolve()
    pin = source_pin(pin_path)
    checkout = args.checkout.resolve()
    exporter = exporter_directory(checkout, args.exporter, pin)
    selected = [case for case in config['cases'] if not args.case or case['name'] in args.case]
    if not selected or (args.case and set(args.case) - {case['name'] for case in selected}):
        raise ValueError('No cases selected or unknown case name')
    if len({case['name'] for case in selected}) != len(selected):
        raise ValueError('Case names must be unique')
    for case in selected:
        budget = case.get('timeout', args.timeout)
        if budget is not None and (not math.isfinite(float(budget)) or float(budget) <= 0):
            raise ValueError('Case timeout must be finite and positive')
        if case.get('expected', 'ACCEPT') not in {'ACCEPT', 'REJECT', 'DECLINED', 'PARSE ERROR'}:
            raise ValueError('Expected value must be a checker verdict, not a resource/setup failure')
    run_root = root / unique
    run_root.mkdir()
    results = []
    atomic_json(run_root / 'results.json', {'source': pin, 'runs': results, 'status': 'running'})
    for case in selected:
        name = case['name']
        if not name or '/' in name or name in ('.', '..'):
            raise ValueError('Invalid case name')
        started = time.monotonic()
        try:
            source, info = export_case(checkout, exporter, pin, case, root / 'exports',
                                       args.timeout, args.memory_gib)
        except (ValueError, RuntimeError, OSError, subprocess.CalledProcessError) as error:
            result = {'case': name, 'checker': 'export', 'verdict': 'SETUP_ERROR',
                      'seconds': time.monotonic() - started, 'passed': False, 'error': str(error)}
            results.append(result)
            atomic_json(run_root / name / 'export-error.json', result)
            atomic_json(run_root / 'results.json', {'source': pin, 'runs': results, 'status': 'running'})
            continue
        if case.get('prefix') is not None:
            parent_info = info
            source, info = prefix_export(source, case['prefix'], run_root / (name + '-prefix'))
            info['export_provenance'] = {'sha256': parent_info['sha256'], 'descriptor': parent_info['descriptor']}
            atomic_json(source.with_suffix('.json'), info)
        for checker in config['checkers']:
            label = checker['name']
            if not label or '/' in label or label in ('.', '..'):
                raise ValueError('Invalid checker name')
            directory = run_root / name / label
            result = checked_run(source, directory, checker, (float(case['timeout']) if case.get('timeout') is not None else args.timeout),
                                 args.memory_gib, case.get('replay', False),
                                 case.get('checked_output', False), case.get('expected', 'ACCEPT'), info,
                                 definition_timeout=args.definition_timeout)
            results.append({'case': name, **result})
            atomic_json(run_root / 'results.json', {'source': pin, 'runs': results})
            if result['verdict'] == 'INTERRUPTED':
                break
        if results[-1]['verdict'] == 'INTERRUPTED':
            break
    lines = ['| Case | Checker | Verdict | Seconds | Checked prefix |',
             '| --- | --- | --- | ---: | ---: |']
    for result in results:
        lines.append(f'| {result["case"]} | {result["checker"]} | {result["verdict"]} | '
                     f'{result["seconds"]:.3f} | {result.get("last_declaration_event", {}).get("checked_prefix", "unknown")} |')
    atomic_json(run_root / 'results.json', {'source': pin, 'runs': results, 'status': 'complete'})
    (run_root / 'summary.md').write_text('\n'.join(lines) + '\n')
    print(str(run_root / 'summary.md'))
    return 0 if all(result['passed'] for result in results) else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(f'ERROR: {error}', file=sys.stderr)
        sys.exit(2)
