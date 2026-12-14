import json,glob,collections,sys
pat=sys.argv[1] if len(sys.argv)>1 else 'tutorial'
rows=[]
for f in sorted(glob.glob(f'_results/rocq4all_{pat}*.json')):
    d=json.load(open(f))
    out=(d.get('stderr') or '')+(d.get('stdout') or '')
    v=[l for l in out.splitlines() if l.startswith('verdict:')]
    stage=v[-1][9:] if v else 'no verdict line'
    rows.append((f.split('rocq4all_')[1][:-5], d.get('status'), d.get('correctness'), stage))
c=collections.Counter((r[2],r[3]) for r in rows)
for k,n in sorted(c.items()): print(n,k)
print('--- incorrect:')
for r in rows:
    if r[2]!='correct': print(r[0], '|', r[1], '|', r[3])
