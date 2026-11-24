import re,sys
def load(fs):
    d={}
    for f in fs:
        for l in open(f,errors='replace'):
            m=re.match(r'theories/(\S+)\.vo \(real: ([\d.]+), user: ([\d.]+)',l)
            if m: d[m.group(1)]=(float(m.group(2)),float(m.group(3)))
    return d
base=load(['t/base.log'])
fin=load(['t/after1.log','t/after2.log','t2/after1.log','t2/after2.log','t3/after1.log'])
rows=[]
for k in sorted(fin):
    if k in base:
        b=base[k][1]; a=fin[k][1]
        rows.append((k,b,a,100*(a-b)/b if b else 0))
    else: rows.append((k,None,fin[k][1],None))
edited=['NestedMvpCtorTyping','NestedMvpBornCtor','NestedMvpBornIdx','NestedMvpBornOld','NestedMvpBornGxS','NestedMvpBornAll','NestedMvpBornBody','NestedMvpBornLx','NestedMvpBornKeyS','ModelNestedEnvTests','NestedEnvConsistency','ModelNestedEnv','ModelNestedTauCert']
print("file | base user s | final user s | delta")
for k,b,a,d in rows:
    if k in edited: print(k,'|',b,'|',a,'|',('%+.1f%%'%d) if d is not None else 'new')
cb=sum(b for k,b,a,d in rows if b is not None); ca=sum(a for k,b,a,d in rows if b is not None)
print('sum common',len([1 for r in rows if r[1] is not None]),'files: %.1f -> %.1f'%(cb,ca))
print('worst (base>3s):')
for k,b,a,d in sorted([r for r in rows if r[1] and r[1]>3],key=lambda r:-r[3])[:6]: print(' ',k,b,a,'%+.1f%%'%d)
