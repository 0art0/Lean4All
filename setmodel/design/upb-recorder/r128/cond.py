import sys,re
s=open(sys.argv[1]).read()
prev=None
while prev!=s:
    prev=s
    s=re.sub(r'\{\|[^{}]*?\|\}','U',s,flags=re.S)
s=re.sub(r'\s+',' ',s)
s=re.sub(r'\(MPdot \(MPfile \[[^\]]*\]\) "(\w+)"\)?,?',r'\1.',s)
s=re.sub(r'MPfile \[[^\]]*\]','M',s)
print(s[:int(sys.argv[2]) if len(sys.argv)>2 else 6000])
