import re
DECL=r'(?:#\[[^\]]*\]\s*)?(?:Local\s+|Global\s+|Polymorphic\s+|Program\s+)*'
OWN=re.compile(r'\s*'+DECL+r'(Lemma|Theorem|Corollary|Fact|Remark|Proposition|Definition|Fixpoint|CoFixpoint|Instance|Example|Record|Class|Inductive|Structure|Variant)\s+([^\s:({\[]+)',re.S)
def sentences(s):
    out=[];i=0;n=len(s);start=0;depth=0
    while i<n:
        if s.startswith('(*',i):
            d=1;i+=2
            while i<n and d:
                if s.startswith('(*',i): d+=1;i+=2
                elif s.startswith('*)',i): d-=1;i+=2
                else: i+=1
            continue
        c=s[i]
        if c=='"':
            i+=1
            while i<n and s[i]!='"': i+=1
            i+=1; continue
        if c=='.' and (i+1>=n or s[i+1].isspace()) and not (i>0 and s[i-1]=='.'):
            out.append((start,i+1)); start=i+1
        i+=1
    if s[start:].strip(): out.append((start,n))
    return out
def strip_comments(t):
    while True:
        m=re.search(r'\(\*',t)
        if not m: return t
        d=0;i=m.start()
        while i<len(t):
            if t.startswith('(*',i): d+=1;i+=2
            elif t.startswith('*)',i):
                d-=1;i+=2
                if d==0: break
            else: i+=1
        t=t[:m.start()]+' '+t[i:]
def items(s):
    ss=sentences(s); res=[]; k=0
    while k<len(ss):
        a,b=ss[k]; t=strip_comments(s[a:b]).strip()
        m=OWN.match(t)
        if m:
            kw,name=m.group(1),m.group(2)
            j=k
            proofy = kw in('Lemma','Theorem','Corollary','Fact','Remark','Proposition','Example')
            if not proofy and k+1<len(ss):
                nt=strip_comments(s[ss[k+1][0]:ss[k+1][1]]).strip()
                if nt.startswith('Proof'): proofy=True
            if kw in('Instance',) and ':=' not in t: proofy=True
            if proofy:
                j=k+1
                while j<len(ss):
                    nt=strip_comments(s[ss[j][0]:ss[j][1]]).strip()
                    nt=re.sub(r'^[\-\+\*\{\}\s]+','',nt)
                    if re.match(r'(Qed|Defined|Admitted|Abort)\s*\.$',nt): break
                    j+=1
            res.append(('own',kw,name,a,ss[j][1])); k=j+1; continue
        res.append(('other',t,None,a,b)); k+=1
    return res
