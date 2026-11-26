import re,sys,os
S='/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r136'
names=set(open(S+'/envl.txt').read().split())
files=sys.argv[1:]
pat=re.compile(r'(?<![\w\'.])(?:@)?(?:NestedMvpCtorTyping\.)?([A-Za-z_][\w\']*)')
tot=0
for f in files:
    if not os.path.exists(f): continue
    s=open(f).read()
    if re.search(r'hidx\s*:\s*(is_true\s*)?\(?\s*mvp_indexed_capb3\b',s): W='mvp_indexed_capb3_asmb _ _ _ _ hidx'
    else: W='mvp_indexed_capb_asmb _ _ _ _ hidx'
    out=[];i=0;n=0
    edits=[]
    for m in pat.finditer(s):
        if m.group(1) not in names: continue
        # skip definitions headers
        pre=s[max(0,m.start()-12):m.start()]
        if re.search(r'(Lemma|Theorem|Definition|Let|Corollary)\s+$',pre): continue
        j=m.end();depth=0
        while j<len(s):
            c=s[j]
            if c=='(' and s.startswith('(mvp_indexed_capb',j): break
            if c=='(':
                depth+=1
            elif c==')':
                if depth==0: break
                depth-=1
            elif c=='.' and depth==0 and (j+1>=len(s) or s[j+1] in ' \n'): break
            elif depth==0 and s.startswith('hidx',j) and not (s[j-1].isalnum() or s[j-1] in "_'") and not (j+4<len(s) and (s[j+4].isalnum() or s[j+4] in "_'")):
                edits.append((j,j+4,'('+W+')'));break
            elif depth==1 and s.startswith('(hidx := hidx)',j-1):
                edits.append((j+8,j+12,'('+W+')'));break
            j+=1
    for a,b,r in sorted(set(edits),reverse=True):
        s=s[:a]+r+s[b:];n+=1
    if n:
        open(f,'w').write(s); print(n,f); tot+=n
print('total',tot)
