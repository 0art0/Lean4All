import re,sys,pickle,os,json
sys.path.insert(0,os.path.dirname(__file__))
import seg
T='/home/rocq4lean/wt-setmodel-m6/setmodel/theories'
P='MetaRocq.SetModel.'
FILES=sys.argv[2].split(',')
need=set(open(sys.argv[1]).read().split())
bad=pickle.load(open(sys.argv[1]+'.bad','rb'))
def binders(t):
    # t: text after Context/Variable keyword
    res=[];i=0;n=len(t)
    while i<n:
        c=t[i]
        if c=='`': i+=1; continue
        if c in '({[':
            close={'(':')','{':'}','[':']'}[c]; d=0;j=i
            while j<n:
                if t[j] in '({[': d+=1
                elif t[j] in ')}]': d-=1
                if d==0: break
                j+=1
            inner=t[i+1:j]; impl = c in '{['
            # names before top-level ':'
            dd=0;k=0
            while k<len(inner):
                if inner[k] in '({[': dd+=1
                elif inner[k] in ')}]': dd-=1
                elif inner[k]==':' and dd==0: break
                k+=1
            names=inner[:k].split() if k<len(inner) else []
            if t[i-1:i]=='`' and not names: names=['_']
            for nm in names: res.append((nm,impl))
            i=j+1; continue
        i+=1
    return res
def plan(f):
    s=open(os.path.join(T,f+'.v')).read()
    its=seg.items(s); scopes=[]; out=[]
    for it in its:
        if it[0]=='other':
            t=it[1]
            m=re.match(r'Section\s+(\S+)\s*\.',t)
            if m: scopes.append([]); out.append(('keep',it)); continue
            m=re.match(r'End\s+(\S+)\s*\.',t)
            if m and scopes:
                scopes.pop(); out.append(('keep',it))
                out.append(('realias',[v for sc in scopes for v in sc],len(scopes)+1)); continue
            m=re.match(r'(Context|Variables?|Hypothes[ie]s)\s+(.*)',t,re.S)
            if m and scopes:
                b=m.group(2)
                if m.group(1)!='Context' and not b.lstrip().startswith(('(','{','[')):
                    nm=b.split(':')[0].split(); scopes[-1]+= [(x,False) for x in nm]
                else: scopes[-1]+=binders(b)
            out.append(('keep',it)); continue
        _,kw,name,a,b=it; full=P+f+'.'+name
        if full in need: out.append(('need',it)); continue
        if kw in('Record','Class','Inductive','Structure','Variant'):
            out.append(('drop',it)); continue
        if full in bad: out.append(('drop',it)); continue
        if scopes: out.append(('alias',it,[v for sc in scopes for v in sc],len(scopes))); continue
        out.append(('drop',it))
    return s,out
if __name__=='__main__':
    mode=sys.argv[3]
    if mode=='about':
        lines=['Set Printing Width 100000.']
        imps=' '.join(FILES)
        lines.insert(0,'From MetaRocq.SetModel Require '+imps+'.')
        for f in FILES:
            s,out=plan(f)
            for o in out:
                if o[0]=='alias': lines.append('About %s.%s.'%(f,o[1][2]))
        open(sys.argv[4],'w').write('\n'.join(lines)+'\n')
