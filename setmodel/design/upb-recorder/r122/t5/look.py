import re,sys
S=sys.argv[1]
def parse(side):
    out=[]
    for m in re.finditer(r'\((Level\.lzero|Level\.level "([^"]+)"), (\d+)\)', side):
        out.append(('0' if m.group(1)=='Level.lzero' else m.group(2), int(m.group(3))))
    return frozenset(out)
tabs={}
for nm in ('cert','false'):
    d={}
    for l in open(f'{S}/cert/{nm}.txt'):
        if '|' not in l: continue
        a,b=l.split(' | ')
        d[(parse(a),parse(b))]=1
    tabs[nm]=d
def srt(s):
    return frozenset((x.strip(),0) for x in s.split(','))
short=lambda fs: '['+','.join(sorted(x.replace('MetaRocq.','').replace('Common.','').replace('PCUIC.','').replace('Utils.','')+('+%d'%i if i else '') for x,i in fs))+']'
for l in open(f'{S}/rec/out/q_ent.out'):
    if not l.startswith('ENT ENTRY'): continue
    m=re.match(r'ENT ENTRY (\d+) old=(\d) ncaps=(\d+) capsorts=\[(.*?)\] okb_syn=(\d) okb_u=(\d) bodysort@k=(\S+) copysort=(\S+) KEY (.*)',l)
    if not m: print('NOPARSE',l[:80]); continue
    e=int(m.group(1))
    if m.group(6)=='1': continue
    caps=re.findall(r'Type\(\[(.*?)\]\)|(Prop|SProp)',m.group(4))
    bs=re.match(r'Type\(\[(.*?)\]\)',m.group(7))
    print('ENTRY',e,'old=',m.group(2),'body',short(srt(bs.group(1))) if bs else m.group(7))
    print('   key head:', m.group(9)[:70])
    for c,p in caps:
        if p: print('   cap',p); continue
        k=(srt(c),srt(bs.group(1)))
        st='CERT-TRUE' if k in tabs['cert'] else 'CERT-FALSE' if k in tabs['false'] else ('syntactic(subset)' if srt(c)<=srt(bs.group(1)) else 'UNKNOWN')
        print('   cap',short(srt(c)),'<= body ?',st)
