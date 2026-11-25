import re,sys
S=sys.argv[1]
def mk(s):
    return 'mk [' + '; '.join('(Level.lzero, 0)' if x.strip()=='0' else '(Level.level "%s", 0)' % x.strip() for x in s.split(',')) + ']'
seen=[]
for l in open(f'{S}/rec/out/q_ent.out'):
    m=re.match(r'ENT ENTRY (\d+) old=(\d) ncaps=(\d+) capsorts=\[(.*?)\] okb_syn=(\d) okb_u=(\d) bodysort@k=(\S+) copysort=(\S+) KEY',l)
    if not m or m.group(6)=='1': continue
    bs=re.match(r'Type\(\[(.*?)\]\)',m.group(7)).group(1)
    for c in re.findall(r'Type\(\[(.*?)\]\)',m.group(4)):
        ln=mk(c)+' | '+mk(bs)
        if ln not in seen: seen.append(ln)
open(f'{S}/cert/new_t5.txt','w').write('\n'.join(seen)+'\n')
print(len(seen))
