import sys
K=int(sys.argv[1]); out=sys.argv[2]
it=lambda p,d: ((p%5)-d*(p//5))%5
lines=[[p for p in range(25) if it(p,d)==c] for d in range(5) for c in range(5)]
nv=0
def new():
    global nv; nv+=1; return nv
x=[[new() for k in range(K)] for p in range(25)]
cl=[]
for L in lines:
    for p in range(25):
        if p in L: continue
        ys=[]
        for k in range(K):
            y=new(); ys.append(y); cl.append([-y,x[p][k]])
            for q in L: cl.append([-y,-x[q][k]])
        cl.append(ys)
# symmetry breaking: columns sorted lexicographically decreasing (as bit strings over p=0..24) -- simple: x[0][k] >= x[0][k+1] chain plus lex via aux
# lex-leader for adjacent columns: col_k >=lex col_{k+1}
for k in range(K-1):
    # e_i: columns equal on rows < i
    e=new(); cl.append([e])
    for p in range(25):
        a=x[p][k]; b=x[p][k+1]
        cl.append([-e,a,-b])   # if equal so far, not (a=0,b=1)
        e2=new()
        # e2 <-> e and (a==b)
        cl.append([-e2,e]); cl.append([-e2,a,-b]); cl.append([-e2,-a,b])
        cl.append([e2,-e,a,b]); cl.append([e2,-e,-a,-b])
        e=e2
with open(out,'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n')
    for c in cl: f.write(' '.join(map(str,c))+' 0\n')
print(nv,len(cl))
