import re,sys
src=open(sys.argv[1]).read().split('\n')
lo,hi=int(sys.argv[2]),int(sys.argv[3])
out=[];skip=False
for i,l in enumerate(src[lo-1:hi],start=lo):
    if re.match(r'(Lemma|Theorem|Corollary|Remark|Fact) ',l): skip=True; out.append('(* dropped: %s *)'%l.split(':')[0].split('(')[0].strip()); continue
    if skip:
        if re.match(r'(Qed|Defined)\.',l.strip()) : skip=False
        continue
    out.append(l)
print('\n'.join(out))
