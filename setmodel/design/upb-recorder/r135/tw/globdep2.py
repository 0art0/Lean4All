import re,sys,glob,collections,pickle
T='/home/rocq4lean/wt-setmodel-m6/setmodel/theories'
own=collections.defaultdict(set); lines_of={}; order={}
for g in glob.glob(T+'/*.glob'):
    mod=None; cur=None; vmap={}
    for ln in open(g,errors='replace'):
        if ln.startswith('F'): mod=ln[1:].strip(); continue
        m=re.match(r'var\s+(\d+):(\d+) (\S+) (\S+)',ln)
        if m:
            a,b,sec,name=m.groups(); key=mod+'#'+name+'@'+a
            vmap[name]=key; cur=key; own[key]; lines_of[key]=(int(a),int(a)); continue
        if re.match(r'sec ',ln): cur=None; continue
        m=re.match(r'(prf|def|rec|ind|abbrev|inst|scheme|class) (\d+):(\d+) (\S+) (\S+)',ln)
        if m:
            k,a,b,sec,name=m.groups(); full=mod+'.'+name
            if k in('rec','ind','class'): cur=None; continue
            cur=full; own[cur]; lines_of[cur]=(int(a),None); continue
        m=re.match(r'R(\d+):(\d+) (\S+) (\S+) (\S+) (\S+)',ln)
        if m and cur:
            _,_,lib,sec,name,kind=m.groups()
            if kind=='var':
                if name in vmap: own[cur].add(vmap[name])
            elif name!='<>': own[cur].add(lib+'.'+name)
pickle.dump((dict(own),lines_of),open(sys.argv[1],'wb')); print(len(own))
