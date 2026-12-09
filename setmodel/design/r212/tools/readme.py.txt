# readme.py <README> <cum.json>: point links at hosts, rewrite snippet Require lines like clients; print changed block indices
import json,re,sys
R,Cf=sys.argv[1:3]; C=json.load(open(Cf))['map']; s=open(R).read()
def host(x): return C[x][0]
s=re.sub(r'\]\(theories/(?:Nested/)?(\w+)\.v\)',lambda m:'](theories/Nested/%s.v)'%host(m.group(1)) if m.group(1) in C else m.group(0),s)
REQ=re.compile(r'((?:From\s+MetaRocq\.SetModel\s+)?Require\s+(Import|Export)((?:\s+[\w\']+(?:\.[\w\']+)*)+?)\s*\.)(?=\s)')
parts=re.split(r'(```coq\n.*?```)',s,flags=re.S); changed=[]
for i,p in enumerate(parts):
    if not p.startswith('```coq'): continue
    def f(m):
        toks=m.group(3).split(); hit=[t for t in toks if t in C]
        if not hit: return m.group(0)
        body=m.group(3); seen=set(t for t in toks if t not in C); out=''
        for w in re.split(r'(\s+)',body):
            if w and not w.isspace():
                u=host(w) if w in C else w
                if w in C and u in seen:
                    out=out.rstrip(); continue
                seen.add(u); out+=u
            else: out+=w
        head=m.group(1)[:m.group(1).index(m.group(2))+len(m.group(2))]
        return head+out+'.\n'+m.group(2)+' '+' '.join('MetaRocq.SetModel.Nested.%s.%s'%(host(t),t) for t in hit)+'.'
    q=REQ.sub(f,p)
    if q!=p: changed.append(i); parts[i]=q
open(R,'w').write(''.join(parts)); print('changed blocks',changed)
