import sys,re
# parse.py out pairs -> prints "T line" / "F line"
out=open(sys.argv[1]).read()
i=out.index('cres =')
body=out[i:out.index(': list bool',i)]
bs=re.findall(r'\b(true|false)\b',body)
ps=[l.rstrip('\n') for l in open(sys.argv[2])]
assert len(bs)==len(ps),(len(bs),len(ps))
for b,p in zip(bs,ps): print(('T ' if b=='true' else 'F ')+p)
