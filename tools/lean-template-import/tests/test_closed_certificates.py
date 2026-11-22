#!/usr/bin/env python3
"""Checked closed certificates and computed divisors; original proofs and forgeries."""
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
resource.setrlimit(resource.RLIMIT_STACK, (-1, -1))
checker = Path(sys.argv[1] if len(sys.argv)>1 else 'pipeline/checker.exe').resolve()
fixture = Path(__file__).with_name('ClosedCertificates.ndjson')
rows = [json.loads(line) for line in fixture.read_text().splitlines()]
def run(args, expected):
    result = subprocess.run([str(checker), *map(str,args)], capture_output=True, text=True, timeout=120)
    assert result.returncode == expected, (args,result.returncode,result.stdout,result.stderr)
with tempfile.TemporaryDirectory(prefix='closed-certificates-') as temp:
    temp = Path(temp)
    # Clone only the last proof's expression DAG; preserve its declared type,
    # every imported declaration, and all original expression records.
    expressions = {row['ie']:row for row in rows if 'ie' in row}
    fresh = []
    memo = {}
    next_id = max(expressions)+1
    def clone(index):
        global next_id
        if index in memo:
            return memo[index]
        row = expressions[index]
        copy = dict(row)
        if str(row.get('natVal')) == '1':
            copy['natVal'] = '2'
        for form,fields in [('letE',('type','value','body')),
                            ('lam',('type','body')),('forallE',('type','body')),
                            ('app',('fn','arg')),('proj',('struct',))]:
            if form in row:
                copy[form] = dict(row[form])
                for field in fields:
                    copy[form][field] = clone(row[form][field])
        if copy == row:
            memo[index] = index
            return index
        copy['ie'] = next_id
        next_id += 1
        fresh.append(copy)
        memo[index] = copy['ie']
        return copy['ie']
    assert 'thm' in rows[-1]
    new_body = clone(rows[-1]['thm']['value'])
    assert fresh and new_body != rows[-1]['thm']['value']
    changed = rows[:-1]+fresh+[{'thm':dict(rows[-1]['thm'],value=new_body)}]
    wrong = temp/'wrong-data.ndjson'
    wrong.write_text(''.join(json.dumps(row,separators=(',',':'))+'\n' for row in changed))
    zero = next(row['ie'] for row in rows if str(row.get('natVal'))=='0')
    forged = list(rows)
    assert 'thm' in forged[-1]
    forged[-1] = {'thm':dict(forged[-1]['thm'],value=zero)}
    bad = temp/'forged-proof.ndjson'
    bad.write_text(''.join(json.dumps(row,separators=(',',':'))+'\n' for row in forged))
    for incremental in (False,True):
        mode = ['--incremental','--lean'] if incremental else ['--lean']
        output = temp/('incremental.raw' if incremental else 'whole.raw')
        run([*mode,fixture,output],0)
        run(['--rocq',output],0)
        run([*mode,wrong],1)
        run([*mode,bad],1)
        print('PASS closed certificates', 'incremental' if incremental else 'whole',
              '(original proofs, raw replay, wrong data and forged proofs)',flush=True)
