import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('downstream_arena', ROOT / 'tools/downstream-arena/arena.py')
ARENA = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ARENA)


class ArenaTests(unittest.TestCase):
    def test_prefix_and_inventory(self):
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            source = work / 'export.ndjson'
            rows = [{'meta': {'format': {'version': '3.1.0'}}}, {'in': 1},
                    {'def': {'name': 1}}, {'ie': 0}, {'thm': {'name': 2}}]
            source.write_text(''.join(json.dumps(row) + '\n' for row in rows))
            original = source.read_bytes()
            prefix, info = ARENA.prefix_export(source, 1, work / 'prefix')
            self.assertEqual(info['source_declaration_records'], 1)
            self.assertEqual(len(prefix.read_text().splitlines()), 3)
            self.assertEqual(info['sha256'], ARENA.digest(prefix))
            self.assertEqual(source.read_bytes(), original)
            with self.assertRaises(ValueError):
                ARENA.prefix_export(source, 3, work / 'short')
            self.assertFalse((work / 'short/input.ndjson').exists())
            self.assertFalse((work / 'short/input.partial').exists())

    def test_outcome_requires_both_exit_and_verdict(self):
        with tempfile.TemporaryDirectory() as work:
            for index, (code, word, expected) in enumerate([
                    (0, 'ACCEPT', 'ACCEPT'), (1, 'REJECT', 'REJECT'),
                    (2, 'DECLINED', 'DECLINED'), (2, 'PARSE ERROR', 'PARSE ERROR'),
                    (0, 'REJECT', 'ERROR'), (1, 'ACCEPT', 'ERROR'),
                    (0, '', 'ERROR'), (3, 'ACCEPT', 'ERROR')]):
                result = ARENA.process_run([sys.executable, '-c',
                    f'print({word!r}); raise SystemExit({code})'],
                    Path(work) / str(index), 5, 1)
                self.assertEqual(result['verdict'], expected)

    def test_final_event_and_timeout_group(self):
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            script = ('import os,json; from pathlib import Path; '
                      'Path(os.environ["ROCQ4ALL_PROGRESS_FILE"]).write_text('
                      'json.dumps({"event":"checked","checked_prefix":7})+"\\n"); print("ACCEPT")')
            result = ARENA.process_run([sys.executable, '-c', script], work / 'fast', 5, 1)
            self.assertEqual(result['last_declaration_event']['checked_prefix'], 7)
            pid_file = work / 'child.pid'
            script = ('import subprocess,sys,time; from pathlib import Path; '
                      'p=subprocess.Popen([sys.executable,"-c","import time;time.sleep(60)"]); '
                      f'Path({str(pid_file)!r}).write_text(str(p.pid)); time.sleep(60)')
            result = ARENA.process_run([sys.executable, '-c', script], work / 'slow', .4, 1)
            self.assertEqual(result['verdict'], 'TIMEOUT')
            self.assertTrue(result['timeout'])
            pid = int(pid_file.read_text())
            status = Path(f'/proc/{pid}/status')
            self.assertTrue(not status.exists() or '\nState:\tZ' in status.read_text())
            with patch.object(ARENA, 'resident', side_effect=KeyboardInterrupt):
                result = ARENA.process_run([sys.executable, '-c', 'import time;time.sleep(60)'],
                                            work / 'interrupt', 5, 1)
            self.assertEqual(result['verdict'], 'INTERRUPTED')


    def test_per_definition_deadlines_without_global_timeout(self):
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            common = ('import os,json,time; from pathlib import Path; '
                      'p=Path(os.environ["ROCQ4ALL_PROGRESS_FILE"]); '
                      'f=p.open("w"); '
                      'emit=lambda r:(f.write(json.dumps(r)+"\\n"),f.flush())\n')
            slow = common + ('emit({"event":"start","declaration":"slow",'
                             '"checked_prefix":5,"timestamp_unix_seconds":time.time()}); time.sleep(60)')
            result = ARENA.process_run([sys.executable, '-c', slow], work / 'slow', None, 1,
                                       definition_timeout=.15)
            self.assertEqual(result['verdict'], 'TIMEOUT')
            self.assertEqual(result['timeout_scope'], 'declaration')
            self.assertEqual(result['timed_out_declaration']['declaration'], 'slow')
            self.assertIsNone(result['global_timeout_seconds'])
            quick = common + ('for i in range(3):\n'
                ' emit({"event":"start","declaration":str(i),"timestamp_unix_seconds":time.time()})\n'
                ' time.sleep(.08)\n'
                ' emit({"event":"checked","declaration":str(i),"checked_prefix":i+1,"declaration_seconds":.08})\n'
                'print("ACCEPT")')
            result = ARENA.process_run([sys.executable, '-c', quick], work / 'quick', None, 1,
                                       definition_timeout=.15)
            self.assertEqual(result['verdict'], 'ACCEPT')
            self.assertGreater(result['seconds'], .15)
            self.assertEqual(result['last_declaration_event']['checked_prefix'], 3)
            late = common + ('emit({"event":"checked","declaration":"too_slow",'
                             '"declaration_seconds":.2}); print("ACCEPT")')
            result = ARENA.process_run([sys.executable, '-c', late], work / 'late', None, 1,
                                       definition_timeout=.15)
            self.assertEqual(result['verdict'], 'TIMEOUT')
            self.assertEqual(result['timed_out_declaration']['declaration'], 'too_slow')

    def test_checked_run_replay_and_input_unchanged(self):
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            source = work / 'input.ndjson'
            source.write_text('{"meta": {}}\n{"def": {}}\n')
            script = work / 'checker.py'
            script.write_text('import pathlib,sys\n'
                              'if len(sys.argv)>2:pathlib.Path(sys.argv[2]).write_bytes(pathlib.Path(sys.argv[1]).read_bytes())\n'
                              'print("ACCEPT")\n')
            checker = {'name': 'fake', 'command': [sys.executable, str(script), '{input}', '{output}'],
                       'replay_command': [sys.executable, str(script), '{output}']}
            result = ARENA.checked_run(source, work / 'run', checker, 5, 1, replay=True)
            self.assertTrue(result['passed'])
            self.assertTrue(result['input_unchanged'])
            self.assertEqual(result['checked_sha256'], ARENA.digest(source))
            with self.assertRaises(FileExistsError):
                ARENA.checked_run(source, work / 'run', checker, 5, 1)

    def test_export_cache_and_atomic_failure(self):
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            exporter = work / 'exporter'
            exporter.mkdir()
            for name in ('Main.lean', 'Export.lean', 'Export.olean'):
                (exporter / name).write_text(name)
            payload = b'{"meta":{}}\n{"def":{"irreducible":false}}\n'
            def fake(command, directory, *args, **kwargs):
                directory.mkdir(parents=True, exist_ok=True)
                if kwargs.get('stdout_path'):
                    kwargs['stdout_path'].write_bytes(payload)
                return {'verdict': 'SUCCESS', 'exit': 0}
            pin = {'revision': 'a' * 40, 'subdirectory': 'cslib'}
            case = {'module': 'Cslib', 'declarations': ['WellFounded.fixF_eq']}
            with patch.object(ARENA, 'lean_environment', return_value=('lake', 'lean', {})), \
                    patch.object(ARENA, 'process_run', side_effect=fake) as process:
                source, info = ARENA.export_case(work, exporter, pin, case, work / 'exports', 5, 1)
                self.assertEqual(source.read_bytes(), payload)
                self.assertEqual(process.call_count, 2)
                self.assertEqual(info['sha256'], ARENA.digest(source))
                ARENA.export_case(work, exporter, pin, case, work / 'exports', 5, 1)
                self.assertEqual(process.call_count, 2)
                source.write_bytes(b'corrupt')
                def fail(command, directory, *args, **kwargs):
                    result = fake(command, directory, *args, **kwargs)
                    if kwargs.get('stdout_path'):
                        result['verdict'] = 'ERROR'
                    return result
                process.side_effect = fail
                with self.assertRaises(RuntimeError):
                    ARENA.export_case(work, exporter, pin, case, work / 'exports', 5, 1)
                self.assertEqual(source.read_bytes(), b'corrupt')
                self.assertFalse(list((work / 'exports').glob('*.partial')))

    @unittest.skipUnless((ROOT / 'pipeline/checker.exe').exists(), 'Build the checker first')
    def test_actual_checker_progress_and_late_parse_error(self):
        source = ROOT / 'tools/lean-template-import/tests/FixFEqNightly.ndjson'
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            checker = ARENA.default_checker(ROOT / 'pipeline/checker.exe')
            result = ARENA.checked_run(source, work / 'valid', checker, 30, 2, replay=True)
            self.assertTrue(result['passed'])
            checked = (work / 'valid/checked.ndjson').read_text().splitlines()
            actual = sum(line.startswith(('{"rconst"', '{"rinductive"')) for line in checked)
            self.assertEqual(result['last_declaration_event']['checked_prefix'], actual)
            self.assertEqual(result['last_declaration_event']['event'], 'checked')
            self.assertEqual(result['replay']['last_declaration_event']['checked_prefix'], actual)
            broken = work / 'late.ndjson'
            broken.write_bytes(source.read_bytes() + b'{}\n')
            result = ARENA.checked_run(broken, work / 'invalid', checker, 30, 2,
                                       expected='PARSE ERROR')
            self.assertTrue(result['passed'])
            self.assertGreater(result['last_declaration_event']['checked_prefix'], 0)

    def test_suite_records_export_failures(self):
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            pin = work / 'source.json'
            pin.write_text(json.dumps({'revision': 'a' * 40}))
            config = work / 'suite.json'
            config.write_text(json.dumps({'version': 1, 'source': 'source.json',
                'cases': [{'name': 'broken', 'module': 'Cslib'}],
                'checkers': [{'name': 'unused', 'command': ['unused']}]}))
            with patch.object(sys, 'argv', ['arena.py', 'suite', '--config', str(config),
                    '--checkout', str(work), '--results', str(work / 'runs')]), \
                    patch.object(ARENA, 'export_case', side_effect=RuntimeError('build failure')):
                self.assertEqual(ARENA.main(), 1)
            report = json.loads(next((work / 'runs').glob('*/results.json')).read_text())
            self.assertEqual(report['status'], 'complete')
            self.assertEqual(report['runs'][0]['verdict'], 'SETUP_ERROR')
            self.assertFalse(report['runs'][0]['passed'])

    def test_unknown_cases_and_pin_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'pin.json'
            path.write_text(json.dumps({'revision': 'master'}))
            with self.assertRaises(ValueError):
                ARENA.source_pin(path)
        result = subprocess.run([sys.executable, str(ROOT / 'tools/downstream-arena/arena.py'),
            'suite', '--checkout', '/nonexistent', '--case', 'unknown', '--results', '/tmp'], capture_output=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn(b'unknown case', result.stderr)


if __name__ == '__main__':
    unittest.main()
