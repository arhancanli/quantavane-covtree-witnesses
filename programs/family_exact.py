"""Theorem 2 of the paper, for r = 2, 3, 4 (m = 2r-1, e = 3(r-1)). Needs numpy.
X = points of F_2^e (level 1) + all affine hyperplanes (level 2, above their points); a top lies above all of X except one hyperplane.
Q = X + tops of A u C. (a) lists ALL up-sets of size r of Q (generic, from the order relation only), so all n-down-sets;
(b) type of each: explicit isomorphism onto a representative, checked relation by relation; invariant = sum of the omitted indicator functions;
(c) no overlap r' < r works: for the fixed copy A' and every C' with |C'\\A'| = r', a fourth type of m-set appears."""
import sys, itertools as it, numpy as np
def par(x): return bin(x).count("1") & 1
def build(r):
    m=2*r-1; e=3*(r-1); N=1<<e
    F=[(f,c) for f in range(1,N) for c in (0,1)]            # l(x)=f.x+c ; hyperplane {l=1}
    ix={l:i for i,l in enumerate(F)}
    P=np.array([[par(f&x)^c for (f,c) in F] for x in range(N)],dtype=bool)
    b=[1<<i for i in range(e)]; K=b[:r-1]; a=b[r-1:2*r-2]; c=b[2*r-2:]
    xr=lambda v: __import__("functools").reduce(lambda s,t:s^t,v,0)
    A=[(f,0) for f in K+a]+[(xr(K+a),0)]; C=[(f,0) for f in K+c]+[(xr(K+c),1)]
    U=list(dict.fromkeys(A+C)); assert len(U)==m+r
    return m,e,N,F,ix,P,A,C,U
def upsets(r,N,F,P,U,ix):
    nF=len(F); n=N+nF+len(U); up=[0]*n                       # strict up-sets as bit masks
    tops=[(N+nF+j,ix[l]) for j,l in enumerate(U)]
    for h in range(nF): up[N+h]=sum(1<<t for t,o in tops if o!=h)
    alltop=sum(1<<t for t,o in tops)
    for x in range(N): up[x]=alltop|sum(1<<(N+int(h)) for h in np.nonzero(P[x])[0])
    layer={0}
    for _ in range(r):
        layer={R|(1<<x) for R in layer for x in range(n) if not (R>>x)&1 and up[x]&~R==0}
    return n,layer
def solve_map(src,dst,e):
    """affine map x->Lx+t with dst_i(Lx+t)=src_i(x) for independent linear parts"""
    def complete(v):
        v=list(v); red=[]
        def red_(x):
            for p in red: x=min(x,x^p)
            return x
        for x in v:
            y=red_(x); assert y; red.append(y); red.sort(reverse=True)
        for i in range(e):
            y=red_(1<<i)
            if y: v.append(1<<i); red.append(y); red.sort(reverse=True)
        return v
    S=complete([f for f,_ in src]); D=complete([f for f,_ in dst]); cs=[c for _,c in src]+[0]*e; cd=[c for _,c in dst]+[0]*e
    key={sum(par(D[i]&y)<<i for i in range(e)):y for y in range(1<<e)}
    return np.array([key[sum((par(S[i]&x)^cs[i]^cd[i])<<i for i in range(e))] for x in range(1<<e)])
def rank_type(M):
    """'A' sum 0, 'C' sum 1, all proper subsets non-constant; 'B' no nonempty subset has constant sum; else 'X'"""
    M=list(M); m=len(M)
    for s in range(1,m):
        for S in it.combinations(M,s):
            f=0
            for l in S: f^=l[0]
            if f==0: return 'X'
    f=c=0
    for l in M: f^=l[0]; c^=l[1]
    return 'B' if f else ('C' if c else 'A')
def run(r):
    m,e,N,F,ix,P,A,C,U=build(r); size,layer=upsets(r,N,F,P,U,ix); X=N+len(F)
    assert all(R>>X<<X==R for R in layer), "an up-set of size r meets X"
    cnt={}; rep={}
    pw=P.T                                                    # rows: hyperplanes as subsets of points
    look={pw[h].tobytes():h for h in range(len(F))}
    for R in layer:
        M=[l for j,l in enumerate(U) if not (R>>(X+j))&1]; assert len(M)==m
        s=np.zeros(N,int)
        for l in M: s+=P[:,ix[l]]
        s%=2; t='B' if s.any() and not s.all() else ('C' if s.any() else 'A')
        if t not in rep: rep[t]=M
        g=solve_map(M[:m-1] if t!='B' else M, rep[t][:m-1] if t!='B' else rep[t], e)
        assert sorted(g)==list(range(N))
        inv=np.argsort(g); ph=np.array([look[pw[h][inv].tobytes()] for h in range(len(F))])   # image of each hyperplane
        assert sorted(ph)==list(range(len(F))) and np.array_equal(P[g][:,ph],P)               # isomorphism of X
        assert sorted(ph[ix[l]] for l in M)==sorted(ix[l] for l in rep[t])                    # tops to tops
        cnt[t]=cnt.get(t,0)+1
    print(f"r={r} m={m} e={e} |X|={X} n={X+m} |Q|={size} n-down-sets={len(layer)} types={cnt}",flush=True)
    assert cnt=={"A":1,"C":1,"B":len(layer)-2} and size==X+m+r
    # (c) smaller overlaps. Affine group acts as Sym(A) on A, so K' = first m-r' elements of A.
    for q in range(1,r):
        K=A[:m-q]; good=0; tot=0; sf=sc=0
        for l in K: sf^=l[0]; sc^=l[1]
        for D in it.combinations(F,q-1):
            f=sf; c=sc^1
            for l in D: f^=l[0]; c^=l[1]
            if f==0: continue
            last=(f,c)
            Cc=K+list(D)+[last]
            if q>1 and not (D[-1]<last): continue
            if len(set(Cc))<m or set(Cc)&set(A[m-q:]): continue
            tot+=1; un=A+list(D)+[last]
            S=A[m-q:]+list(D)+[last]                          # the symmetric difference, 2q < m elements
            ff=0
            for l in S: ff^=l[0]
            bad = ff==0 and len(S)<m                          # then every m-set containing S is a fourth type
            if not bad: good+=1
            elif tot%5000==1: assert rank_type(S+[l for l in un if l not in S][:m-2*q])=='X'
        print(f"   overlap r'={q}: {tot} candidates C', admissible: {good}",flush=True); assert good==0
if __name__=="__main__":
    for r in map(int,sys.argv[1:]): run(r)
    print("ALL CHECKS PASSED")
