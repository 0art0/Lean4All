import re,sys
G={};N={}
for l in open(sys.argv[1]):
    m=re.match(r'RK (\d+) (\S+) nidx=\S+ links=\[(.*)\]',l)
    if not m: continue
    k=int(m[1]);N[k]=m[2]
    G[k]=sorted({int(x) for x in re.findall(r'->k(-?\d+)',m[3]) if int(x)>=0 and int(x)!=k})
idx={};low={};st=[];on=set();out=[];c=[0]
sys.setrecursionlimit(10000)
def sc(v):
    idx[v]=low[v]=c[0];c[0]+=1;st.append(v);on.add(v)
    for w in G[v]:
        if w not in idx: sc(w);low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],idx[w])
    if low[v]==idx[v]:
        s=[]
        while True:
            w=st.pop();on.discard(w);s.append(w)
            if w==v:break
        out.append(s)
for v in G:
    if v not in idx: sc(v)
for s in out:
    if len(s)>1: print(len(s),sorted((k,N[k]) for k in s))
