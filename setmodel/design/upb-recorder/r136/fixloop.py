import re,subprocess,sys,os
S='/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r136'
os.chdir('/home/rocq4lean/wt-setmodel-m6/setmodel')
f=sys.argv[1]; base=os.path.basename(f)[:-2]
for it in range(40):
    r=subprocess.run(['bash',S+'/rc.sh','1200',S+'/build/'+base+'.vo',f],capture_output=True,text=True)
    out=r.stdout+r.stderr
    m=None
    for mm in re.finditer(r'File "[^"]*", line (\d+), characters (\d+)-(\d+):\nError',out): m=mm;break
    if not m:
        print('OK' if 'Error' not in out else 'ERR-noloc', f, it); 
        if 'Error' in out: print(out[out.index('Error')-200:][:1500])
        break
    L=open(f).read().split('\n'); ln=int(m.group(1))-1; a=int(m.group(2)); b=int(m.group(3))
    line=L[ln].encode(); seg=line[a:b].decode()
    s3 = 'capb3' in open(f).read() and re.search(r'hidx\s*:\s*(is_true\s*)?\(?\s*mvp_indexed_capb3\b',open(f).read())
    W='(mvp_indexed_capb3_asmb _ _ _ _ hidx)' if s3 else '(mvp_indexed_capb_asmb _ _ _ _ hidx)'
    if seg=='hidx':
        new=line[:a]+W.encode()+line[b:]
    elif re.fullmatch(r'\(mvp_indexed_capb3?_asmb _ _ _ _ hidx\)',seg):
        new=line[:a]+b'hidx'+line[b:]
    elif re.fullmatch(r'mvp_indexed_capb3?_asmb',seg) and line[a-1:a]==b'(' and line[a:].startswith(seg.encode()+b' _ _ _ _ hidx)'):
        new=line[:a-1]+b'hidx'+line[a+len(seg)+len(' _ _ _ _ hidx)'):]
    elif re.fullmatch(r'mvp_indexed_capb3?_asmb _ _ _ _ hidx',seg):
        new=line[:a-1]+b'hidx'+line[b+1:]
    else:
        print('STUCK',f,ln+1,repr(seg)); print(out[m.start():][:2500]); break
    if b'asmb _ _ _ _ (mvp_indexed_capb' in new or b'asmb _ _ _ _ ((' in new: print('STUCK',f,ln+1,'nested'); sys.exit(0)
    L[ln]=new.decode(); open(f,'w').write('\n'.join(L)); print('toggled',ln+1,seg[:30])
