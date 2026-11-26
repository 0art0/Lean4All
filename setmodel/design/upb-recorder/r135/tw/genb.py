import re,sys,os
sys.path.insert(0,os.path.dirname(__file__))
import gen
P='MetaRocq.SetModel.'
T=gen.T; FILES=gen.FILES
ab=open(sys.argv[3]).read()
args=[l for l in ab.splitlines() if l.startswith('Arguments ')]
def parse_args(l):
    toks=re.findall(r'[{\[(][^}\])]*[}\])](?:%\S+)?|\S+',l)[2:]
    res=[]
    for t in toks:
        if t[0] in '{[(':
            inner=t[1:t.index({'{':'}','[':']','(':')'}[t[0]])]
            for nm in inner.split(): res.append((re.sub(r'%.*','',nm),t[0]!='('))
        elif t in('/','!',':'): continue
        else: res.append((re.sub(r'%.*','',t).lstrip('!'),False))
    return res
def imports(f):
    s=re.sub(r'\(\*.*?\*\)','',open(os.path.join(T,f+'.v')).read(),flags=re.S)
    out=set()
    for m in re.finditer(r'From MetaRocq\.SetModel Require (?:Import|Export)?(.*?)\.\s',s,flags=re.S):
        out|=set(m.group(1).split())
    return out
def closure(f,memo={}):
    if f in memo: return memo[f]
    memo[f]=set(); r=set()
    for g in imports(f):
        if os.path.exists(os.path.join(T,g+'.v')): r|={g}|closure(g)
    memo[f]=r; return r
def subst(t):
    t=re.sub(r'\bmvp_indexed_capb_assumptions\b','mvp_indexed_capb3_assumptions',t)
    t=re.sub(r'\bmvp_indexed_capb\b(?!_)','mvp_indexed_capb3',t)
    return t
k=0
for f in FILES:
    s,out=gen.plan(f)
    tw=[g for g in FILES if g in closure(f)]
    res=[]; lastreq=-1; cur={}; albydepth={}; argsof={}
    def mk(name,al,scope):
        names=[v for v,_ in scope]; pos=0; parts=[]
        for nm,impl in al:
            if nm in names[pos:]:
                pos=names.index(nm,pos)+1
                parts.append('(%s:=%s)'%(nm,nm) if impl else nm)
            else: break
        ex='%s.%s %s'%(f,name,' '.join(parts)); cur[name]=ex.strip()
        return '\nLocal Abbreviation %s := (%s) (only parsing).'%(name,ex.strip())
    letab=set()
    def fix(line):
        for nm in letab:
            if '/'+nm in line:
                line=re.sub(r'(?<=[\s\[])-?/'+re.escape(nm)+r'(?![\w\'])','',line)
                line=re.sub(r'\brewrite\s*(?=[.;)}|\]])','idtac',line)
                line=re.sub(r'\brewrite\s+in\b[^.;]*(?=[.;])','idtac',line)
        for nm,ex in cur.items():
            if nm in line:
                line=re.sub(r'(?<![\w\'.@])'+re.escape(nm)+r'(?=\s*\(\s*[\w\']+\s*:=)',lambda m: ex,line)
        return line
    for o in out:
        if o[0]=='realias':
            d=o[2]
            for name in albydepth.pop(d,[]):
                res.append(mk(name,argsof[name],o[1]))
                albydepth.setdefault(d-1,[]).append(name) if d-1>0 else None
            continue
        it=o[1]
        if o[0]=='keep':
            txt=s[it[3]:it[4]]
            m=re.match(r'(\s*)Let\s+(\S+?)\s*(:|:=)',txt)
            if m:
                i=txt.index(':=',m.start(3)); body=txt[i+2:].rstrip()
                letab.add(m.group(2))
                txt=m.group(1)+'Local Abbreviation %s := (%s) (only parsing).'%(m.group(2),fix(body[:-1].strip()))+(('\nLet %s__h := %s.'%(m.group(2),m.group(2))) if re.match(r'(wf|h)',m.group(2)) else '')
            else:
                ma=re.match(r'\s*(?:#\[[^\]]*\]\s*)?Arguments\s+([\w\']+)',txt)
                if ma and (P+f+'.'+ma.group(1)) not in gen.need: continue
                txt=fix(txt)
            res.append(subst(txt))
            if 'Require' in it[1] and it[1].startswith('From'): lastreq=len(res)
        elif o[0]=='need':
            res.append(subst(fix(s[it[3]:it[4]])))
            cur.pop(it[2],None)
        elif o[0]=='alias':
            name=it[2]; al=parse_args(args[k]); k+=1; argsof[name]=al
            res.append(mk(name,al,o[2])); albydepth.setdefault(o[3],[]).append(name)
    imp='\nFrom MetaRocq.SetModel Require Import %s NestedMvpIndexed3 %s.'%(f,' '.join(g+'I3' for g in tw))
    res.insert(lastreq,imp)
    open(os.path.join(sys.argv[4],f+'I3.v'),'w').write('(* Run 135: generated twin of %s at mvp_indexed_capb3. *)\n'%f+''.join(res)+'\n')
print('aliases used',k,'of',len(args))
