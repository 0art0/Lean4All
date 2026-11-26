import pickle,sys,collections
own,lines=pickle.load(open(sys.argv[1],'rb'))
P='MetaRocq.SetModel.'
def isseed(c,refs):
    if c.startswith(P+'NestedMvpIContainer'): return False
    return any(r.startswith(P+'NestedMvpTarget.mvp_indexed_capb') for r in refs)
seeds=set(open(sys.argv[4]).read().split())
bad=set(c for c,r in own.items() if isseed(c,r) or c in seeds)
ch=True
while ch:
    ch=False
    for c,r in own.items():
        if c not in bad and any(x in bad for x in r): bad.add(c); ch=True
fw=set(); seenf=set(); st=sys.argv[2].split(',')
while st:
    c=st.pop()
    if c in fw: continue
    fw.add(c); st+=[x for x in own.get(c,()) if x in own]
    fm=c.split('#')[0].rsplit('.',1)[0] if '#' not in c else c.split('#')[0]
    if fm not in seenf:
        seenf.add(fm); st+=[k for k in own if k.startswith(fm+'#')]
need=sorted(c for c in fw&bad if '#' not in c)
byf=collections.Counter(c.rsplit('.',1)[0].split('.')[-1] for c in need)
print(len(need)); print(byf.most_common())
open(sys.argv[3],'w').write('\n'.join(need))
pickle.dump(bad,open(sys.argv[3]+'.bad','wb'))
