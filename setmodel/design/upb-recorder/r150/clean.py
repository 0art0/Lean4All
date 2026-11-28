import sys,re
s=open(sys.argv[1]).read()
s=re.sub(r"\s+"," ",s)
def collapse(s,key,rep):
    out=[];i=0
    while True:
        j=s.find(key,i)
        if j<0: out.append(s[i:]);break
        out.append(s[i:j]);d=0;k=j
        while True:
            c=s[k]
            if c in "([{": d+=1
            elif c in ")]}":
                d-=1
                if d==0: break
            k+=1
        out.append(rep);i=k+1
    return "".join(out)
s=collapse(s,"(sType","S")
s=collapse(s,"{| Universe.t_set","U")
s=collapse(s,"{| binder_name","b")
s=re.sub(r"\{\| inductive_mind := \((?:MPfile|MPdot) .*?\"([^\"]*)\"\); inductive_ind := (\d+) \|\}",r"I(\1,\2)",s)
s=s.replace("Finished transaction","\nFinished transaction").replace(" = ","\n = ")
print(s)
