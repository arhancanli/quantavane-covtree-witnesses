# Independent brute force with NO assumption on height or shape. Every witness contains a copy of each member as a down-set, so it is
# reached from ONE member by adding maximal elements; ALL down-sets I of the current order are tried as past of the new element.
import sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from independent_search import *
def all_downsets(dn):
    N = len(dn); order = sorted(range(N), key=lambda x: bin(dn[x]).count('1')); res = [0]
    for x in order:                      # linear extension: x may be added when its whole past is in
        res += [I | 1 << x for I in res if dn[x] & ~I == 0]
    return res
def brute(node, start, maxsize, log):
    n = node.n; mem = {tuple(sorted(zip(g.h, [bin(d).count('1') for d in g.dn]))) for g in node.m}
    cur = [(start, frozenset({node.cls(start)}))]
    for size in range(n+1, maxsize+1):
        reps = {}; tot = 0; cnt = 0; hist = {}
        for dn, cl in cur:
            N = len(dn); ht = heights(dn); ideals = all_downsets(dn); tot += len(ideals)
            rem = [D for D in downsets_of_size(dn, n-1)]       # n-down-sets of P+x with x: D+x, D an (n-1)-down-set of P containing I
            pro = [(D, [(ht[y], bin(dn[y]).count('1')) for y in bits(D)]) for D in rem]
            for I in ideals:
                hx = 1+max((ht[y] for y in bits(I)), default=0); px = (hx, bin(I).count('1')); c = set(cl); ok = True; todo = []
                for D, inv in pro:
                    if I & ~D: continue
                    if tuple(sorted(inv+[px])) not in mem: ok = False; break
                    todo.append(D)
                if not ok: continue
                q = dn+[I]
                for D in todo:
                    k = node.cls(sub(q, D | 1 << N)[0])
                    if k < 0: ok = False; break
                    c.add(k)
                if not ok: continue
                p = P(q); L = reps.setdefault(p.key, [])
                if any(isos(p, r, True) for r, _ in L): continue
                L.append((p, frozenset(c))); cnt += 1; hist[len(c)] = hist.get(len(c), 0)+1
        wit = hist.get(len(node.m), 0)
        log(f'  size {size}: orders tried {tot}, admissible up to isomorphism {cnt} (by number of members present: {hist}), witnesses {wit}')
        cur = [(p.dn, c) for L in reps.values() for p, c in L]
        if wit: return size
def family(r):                           # family of Theorem 2
    e = 3*(r-1); pts = list(range(2**e)); H = [(f, j) for f in range(1, 2**e) for j in (0, 1)]
    dn = [0]*len(pts); ix = {}
    for f, j in H:
        ix[f, j] = len(dn); dn.append(sum(1 << x for x in pts if (bin(f & x).count('1')+j) & 1))
    full = (1 << len(dn))-1
    b = [1 << i for i in range(e)]; K, p0, p1 = b[:r-1], b[r-1:2*r-2], b[2*r-2:]
    def s(v):
        t = 0
        for a in v: t ^= a
        return t
    T = [(f, 0) for f in K+p0+p1]+[(s(K) ^ s(p0), 0), (s(K) ^ s(p1), 1)]
    assert len(set(T)) == 3*r-1
    return dn+[full & ~(1 << ix[t]) for t in T], len(dn)+2*r-1
def stars(sizes):
    dn = []
    for s in sizes:
        a = len(dn); dn += [0]*s; dn.append(sum(1 << i for i in range(a, a+s)))
    return dn
if __name__ == '__main__':
    t = time.time(); m = sys.argv[1]
    if m == 'r2':
        dn, n = family(2); check_poset(dn); reps, cnt = node_of(dn, n)
        log(f'family r=2: n={n}, |Q|={len(dn)}, classes {len(reps)}, multiplicities {cnt}'); node = Node(reps, n)
        o = sorted(range(len(reps)), key=lambda i: cnt[i])
        for i in o[:int(sys.argv[2])]:
            log(f' brute force from member {i}'); w = brute(node, reps[i].dn, n+2, log); log(f' smallest witness {w}'); assert w == n+2
        log(f' guided search from member {o[0]}: smallest witness {search(node, reps[o[0]].dn, n+2, 3, log)}')
    if m == 'r3':
        dn, n = family(3); reps, cnt = node_of(dn, n); log(f'family r=3: n={n}, |Q|={len(dn)}, classes {len(reps)}, multiplicities {cnt}'); assert len(reps) == 3
    if m == 'stars':
        for r in (1, 2):
            for k in (4, 5):
                if k-3 > r+1: continue
                sz = [r, r]+[r+j for j in range(1, k-2)]; dn = stars(sz); n = 2*r+2; reps, cnt = node_of(dn, n)
                log(f'stars {sz}: n={n}, |Q|={len(dn)}, k={len(reps)}'); node = Node(reps, n)
                A = [g for g in reps if sorted(g.h).count(2) == 2]; assert len(A) == 1
                top = min(len(dn), n+r+2); w = brute(node, A[0].dn, top, log); assert w in (None, 3*r+4) and (w or k > 4)
                log(f' smallest witness: {w or "more than "+str(top)}; lower bound of the paper 3r+4 = {3*r+4}')
        for r in range(8, 13):
            for k in range(4, 9):        # number of types for larger r, k
                sz = [r, r]+[r+j for j in range(1, k-2)]; n = 2*r+2; ty = set()
                for q in range(3):
                    for c in combinations(range(len(sz)), q):
                        u = sum(sz[i]+1 for i in c)
                        if u <= n and sum(sz)-sum(sz[i] for i in c) >= n-u: ty.add(tuple(sorted(sz[i] for i in c)))
                assert len(ty) == k
        log('stars: number of types equals k for r=8..12, k=4..8')
    log('ALL CHECKS PASSED')
    log(f'time {time.time()-t:.1f}s')
