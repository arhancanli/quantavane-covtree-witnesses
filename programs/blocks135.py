"""Theorem 1 of the paper (level 135, smallest witness 139): blocks, finite checks (i) and (ii), table, centre rule, and all 135-element
down-sets of Q counted from the order relation. Writes the order Q to order139.txt.
V = F_19, w = 7 (w^3 = 1), D(c,s) = {c+s, c+ws, c+w^2 s}.
Blocks: D(c,s)+{c} for s a square (57 four-sets), D(c,s) for s a non-square (57 triples). X = points p_v and one y_S per block S, y_S > p_v iff v in S;
top u_v above everything in X except the y_S with v in S. Q = X + {u_v : v in W0}."""
import os, itertools as it
from collections import Counter
p=19; w=7; QR={x*x%p for x in range(1,p)}; NR=set(range(1,p))-QR; V=range(p); fs=frozenset
D=lambda c,s:fs((c+s*w**i)%p for i in range(3))
Z={D(c,s)|{c}:c for c in V for s in QR}; T={D(c,s) for c in V for s in NR}; Y=sorted(map(sorted,Z))+sorted(map(sorted,T))
A={z-{c} for z,c in Z.items()}; bad={t|{c} for z,c in Z.items() for t in map(fs,it.combinations(z-{c},2))}
print("4-blocks",len(Z),"3-blocks",len(T),"triangles A",len(A),"bad triples",len(bad),"disjoint families:",not(A&T or A&bad or T&bad))
print("degree of a point",{sum(v in S for S in Y) for v in V},"blocks on a pair",{sum(x in S and y in S for S in Y) for x,y in it.combinations(V,2)})
W0=(1,7,11,2,3,14); print("W0: A-triangles, C-triangles, bad triples:",[[sorted(t) for t in map(fs,it.combinations(W0,3)) if t in F] for F in (A,T,bad)])
print("blocks meeting W0 in >=3 points:",[(S,sorted(set(S)&set(W0))) for S in Y if len(set(S)&set(W0))>2])
for k in (3,4,5,6):
    c=0
    for W in it.combinations(V,k):
        t=[fs(x) for x in it.combinations(W,3)]; c+=any(x in A for x in t) and any(x in T for x in t) and not any(x in bad for x in t)
    print(f"|W|={k}: sets with an A-triangle, a C-triangle and no bad triple: {c}"); assert (c==0)==(k<6)
# is the centre of a 4-block visible in (V,Y)?  third points of the 3-blocks joining z to the other points of the block
third=lambda a,b:next(iter(next(t for t in T if a in t and b in t)-{a,b}))
for nm,sel in (("centre",lambda z,c:[c]),("vertex",lambda z,c:sorted(z-{c}))):
    inv=set()
    for z,c in Z.items():
        for x in sel(z,c):
            t=fs(third(x,y) for y in z-{x}); inv.add((len(t),t in T,t in A,len(t&z),sum(t<=q for q in Z)))
    print(nm,"(size, is 3-block, is A-triangle, meets block, in how many 4-blocks) of the third points:",inv)
a0=D(3,16); print("A-triangle",sorted(a0),"centre 3; stabiliser x->7x+1"); left={t for t in T if t&a0}; print("C-triangles meeting it:",len(left))
while left:
    c=min(left,key=lambda t:(-len(t&a0),sorted(t))); o={c,fs((7*x+1)%p for x in c)}; o|={fs((7*x+1)%p for x in t) for t in o}; left-=o
    b=sorted(t for t in map(fs,it.combinations(a0|c,3)) if t in bad); q=min(b,key=sorted); z,ce=next((z,ce) for z,ce in Z.items() if q<=z and ce in q)
    print(" C-triangle",sorted(c),"-> bad triple",sorted(q),"in the 4-block",sorted(z),"with centre",ce)
# all up-sets of size 4 of Q from the order relation
N=p+len(Y); n=N+6; dn=[[] for _ in range(p)]+[list(S) for S in Y]+[[y for y in range(N) if y<p or v not in Y[y-p]] for v in W0]; up=[0]*n
for x in range(n):
    for y in dn[x]: up[y]|=1<<x
layer={0}
for _ in range(4): layer={R|1<<x for R in layer for x in range(n) if not R>>x&1 and up[x]&~R==0}
print(f"|X|={N} n={N+2} |Q|={n}; up-sets of size 4: {len(layer)}, by number of tops removed {dict(Counter(bin(R>>N).count('1') for R in layer))}")
open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"order139.txt"),"w").write(f"{n}\n"+"\n".join(f"{x}: "+" ".join(map(str,d)) for x,d in enumerate(dn))+"\n")
assert (N,n,len(layer))==(133,139,17) and [sum(1 for t in map(fs,it.combinations(W0,3)) if t in F) for F in (A,T,bad)]==[1,1,0]
print("ALL CHECKS PASSED")
