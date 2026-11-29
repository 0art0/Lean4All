#!/usr/bin/env python3
"""Require actual Boolean conversion of certified worker arithmetic.

The original Lean sparse-bit theorem is checked without alteration. Additional
claims use a dependent identity at P expected -> P actual; forged candidates
must reject false claims and retain ordinary conversion for their actual result.
"""
import argparse
import copy
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from test_verified_measure_worker_equations import Wire

ROOT = Path(__file__).resolve().parents[3]
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '120'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', type=Path)
    args = parser.parse_args()
    checker = args.checker.resolve()
    futures = []
    with tempfile.TemporaryDirectory(prefix='worker-booleans-') as tmp, \
            ThreadPoolExecutor(max_workers=3) as pool:
        directory = Path(tmp)
        for group, fixture in [('sparse', ROOT/'tools/lean-template-import/tests/SparseBitTest.ndjson'),
                               ('bits', ROOT/'pipeline/fixtures/lean/VerifiedBitwiseWorkers.ndjson'),
                               ('division', ROOT/'pipeline/fixtures/lean/VerifiedGcdWorkers.ndjson')]:
            imported = directory/(group+'.ndjson')
            started = time.monotonic()
            run = subprocess.run([str(checker), '--lean', str(fixture), str(imported)],
                                 capture_output=True, text=True, timeout=TIMEOUT)
            assert run.returncode == 0, (group, run.stdout, run.stderr)
            print(f'worker Boolean fixture {group}: ACCEPT ({time.monotonic()-started:.3f}s)', flush=True)
            rows = [json.loads(line) for line in imported.read_text().splitlines()]
            def is_decl(row):
                return any(k in row for k in ('rconst', 'rinductive', 'rcinductive'))
            banks = [r for r in rows if not is_decl(r)]
            declarations = [r for r in rows if is_decl(r)]
            original_ids = {r['ie'] for r in banks if 'ie' in r}
            original_names = {r['in'] for r in banks if 'in' in r}
            rendered_names = {r['in']: r['str']['str'] for r in banks if 'in' in r and 'str' in r}
            huge = (1 << 4096) + 17
            # Recipes are serialized as ordinary calls, never numerical oracles.
            if group == 'sparse':
                recipe = ('land', 1, ('shiftRight', 97, 1))
                cases = [('sparse_beq_true', 'beq', recipe, 0, True, '', 0),
                         ('sparse_beq_false', 'beq', recipe, 1, False, '', 0),
                         ('sparse_wrong', 'beq', recipe, 1, True, '', 1),
                         ('sparse_ble', 'ble', recipe, 0, True, '', 0),
                         ('decide_sparse_false', 'decide_beq', recipe, 1, False, '', 0),
                         ('decide_sparse_true', 'decide_beq', ('land', 1, 1), 1, True, '', 0),
                         ('decide_sparse_wrong', 'decide_beq', recipe, 1, True, '', 1),
                         ('decide_zero_fallback', 'decide_beq', recipe, 0, True, '', 0)]
            elif group == 'bits':
                cases = []
                for operation, value in [('land', huge & 65535), ('lor', huge | 65535),
                                          ('xor', huge ^ 65535)]:
                    recipe = (operation, huge, 65535)
                    cases += [(operation+'_beq', 'beq', recipe, value, True, '', 0),
                              (operation+'_beq_false', 'beq', recipe, value+1, False, '', 0),
                              (operation+'_ble', 'ble', recipe, value, True, '', 0),
                              (operation+'_ble_false', 'ble', value+1, recipe, False, '', 0),
                              (operation+'_wrong', 'beq', recipe, value, False, '', 1)]
                cases += [('nested_workers', 'beq', ('xor', ('land', huge, 65535), 3),
                           (huge & 65535) ^ 3, True, '', 0),
                          ('worker_addition', 'beq', ('add', ('land', huge, 65535), 7),
                           (huge & 65535)+7, True, '', 0),
                          ('forged_comparison_claim', 'beq', ('land', 17, 5), 1, True, 'comparison', 1),
                          ('forged_comparison_fallback', 'beq', ('land', 17, 5), 1, False, 'comparison', 0),
                          ('forged_worker_claim', 'beq', ('land', 1, 0), 0, True, 'worker', 1),
                          ('forged_worker_fallback', 'beq', ('land', 1, 0), 0, False, 'worker', 0)]
            else:
                cases = []
                for operation, divisor, value in [('div', 1000003, huge//1000003),
                                                  ('mod', 1000003, huge%1000003),
                                                  ('gcd', huge, huge),
                                                  ('shiftRight', 4000, huge >> 4000)]:
                    recipe = (operation, huge, divisor)
                    cases += [(operation+'_beq', 'beq', recipe, value, True, '', 0),
                              (operation+'_ble_false', 'ble', value+1, recipe, False, '', 0),
                              (operation+'_wrong', 'beq', recipe, value, False, '', 1)]
                cases += [('division_zero', 'beq', ('div', huge, 0), 0, True, '', 0),
                          ('modulo_zero', 'beq', ('mod', huge, 0), huge, True, '', 0)]
            for label, comparison, left, right, expected, mutation, verdict in cases:
                w = Wire(rows)
                decls = copy.deepcopy(declarations)
                boolean = w.emit('ind', {'name': w.key('Bool'), 'idx': 0, 'us': []})
                def bit(value):
                    return w.emit('construct', {'name': w.key('Bool'), 'idx': 0,
                                                 'cidx': int(value), 'us': []})
                next_name = max(r.get('in', -1) for r in banks) + 1
                parent = next(r['str']['pre'] for r in banks if r.get('in') == w.key('Nat'))
                def clone_candidate(name, body):
                    nonlocal next_name
                    original = next(r['rconst'] for r in decls
                                    if r.get('rconst', {}).get('name') == w.key('Nat', name))
                    key = next_name
                    next_name += 1
                    w.bank.append({'in': key, 'str': {'pre': parent,
                                   'str': json.dumps(['Nat', name], separators=(',', ':'))+'@9001'}})
                    decls.append({'rconst': {**copy.deepcopy(original), 'name': key, 'body': body}})
                    return w.emit('const', {'name': key, 'us': []})
                fake_worker = None
                if mutation == 'worker':
                    fake_worker = clone_candidate('land', w.lam(w.nat, w.lam(w.nat, w.var(1))))
                def term(recipe):
                    if isinstance(recipe, int):
                        return w.emit('natLit', {'name': w.key('Nat'), 'idx': 0, 'value': recipe})
                    operation, a, b = recipe
                    function = fake_worker if fake_worker is not None and operation == 'land' else w.const('Nat', operation)
                    return w.app(function, term(a), term(b))
                if comparison == 'decide_beq':
                    def mono(*parts):
                        prefix = json.dumps(list(parts), separators=(',', ':'))+'@'
                        name = next(r['rconst']['name'] for r in declarations
                                    if 'rconst' in r and rendered_names[r['rconst']['name']].startswith(prefix)
                                    and not r['rconst'].get('univs', {}).get('poly', {}).get('names', []))
                        return w.emit('const', {'name': name, 'us': []})
                    instance = w.app(mono('instBEqOfDecidableEq'), w.nat,
                                     mono('instDecidableEqNat'))
                    function = w.app(mono('BEq', 'beq'), w.nat, instance)
                else:
                    function = w.const('Nat', comparison)
                if mutation == 'comparison':
                    function = clone_candidate(comparison, w.lam(w.nat, w.lam(w.nat, bit(False))))
                call = w.app(function, term(left), term(right))
                def binder(kind, domain, body):
                    return w.emit(kind, {'name': 0, 'binderInfo': 'default', 'type': domain, 'body': body})
                level = next(r['il'] for r in banks if r.get('succ') == 0)
                predicate = binder('forallE', boolean, w.emit('sort', level))
                witness = w.app(w.var(0), bit(expected))
                target = w.app(w.var(1), call)
                typ = binder('forallE', predicate, binder('forallE', witness, target))
                body = w.lam(predicate, w.lam(witness, w.var(0)))
                fresh_banks = [r for r in w.bank if ('ie' in r and r['ie'] not in original_ids)
                               or ('in' in r and r['in'] not in original_names)]
                key = next_name
                records = [*banks, *fresh_banks,
                           {'in': key, 'str': {'pre': parent, 'str': 'WorkerBoolean_'+group+'_'+label}},
                           *decls, {'rconst': {'name': key, 'type': typ, 'body': body, 'univs': 'mono'}}]
                path = directory/(group+'_'+label+'.ndjson')
                path.write_text(''.join(json.dumps(r, separators=(',', ':'))+'\n' for r in records))
                def check(path=path, label=label, verdict=verdict):
                    start = time.monotonic()
                    run = subprocess.run([str(checker), str(path)], capture_output=True,
                                         text=True, timeout=TIMEOUT)
                    assert run.returncode == verdict, (label, verdict, run.returncode, run.stdout, run.stderr)
                    return f'worker Boolean {label}: {run.stdout.strip()} ({time.monotonic()-start:.3f}s)'
                futures.append(pool.submit(check))
        for future in as_completed(futures):
            print(future.result(), flush=True)
        print(f'all {len(futures)} worker Boolean conversion checks passed')


if __name__ == '__main__':
    main()
