# Independent check, written from the definitions only; it shares no code with the other programs. Usage: python3 independent_search.py 135 [0|1|2]
# A poset is a list `dn` of bitmasks (strict past). Everything below works for ANY finite poset.
# Exhaustive search used here (no structural assumption on the members):
#   a smallest witness is a union of one copy of each member (paper, Section 2). It contains a copy of A as a DOWN-SET,
#   so it is A plus elements added one at a time as maximal elements (nothing can be below an element of A).
#   All partial orders in between are down-sets of the witness, so all their n-down-sets are members ("admissible").
#   Heights: a union of copies of members of height 3 has only elements of height <= 3.
#   For a new x (past I, height <= 3): I has only elements of height <= 2, i.e. I is inside L = low elements of P.
#   Take R = a down-set of P with n-1 elements that contains L (possible when |L| <= n-1). R+x must be a member G, so
#   (R, I) = (G - z, past of z) for a maximal z of G and an isomorphism G - z -> R. All isomorphisms are enumerated.
import sys, time, os
from itertools import combinations
sys.setrecursionlimit(10000)
def bits(m):
    while m:
        b = m & -m; yield b.bit_length()-1; m ^= b
def ups(dn):
    up = [0]*len(dn)
    for x, d in enumerate(dn):
        for y in bits(d): up[y] |= 1 << x
    return up
def check_poset(dn):
    for x, d in enumerate(dn):
        assert not d >> x & 1
        for y in bits(d): assert dn[y] & ~d == 0 and not dn[y] >> x & 1
def heights(dn):
    h = {}
    for x in sorted(range(len(dn)), key=lambda x: bin(dn[x]).count('1')):
        h[x] = 1+max((h[y] for y in bits(dn[x])), default=0)
    return [h[x] for x in range(len(dn))]
def sub(dn, mask):                       # induced order on mask, relabelled; returns also old labels
    old = list(bits(mask)); new = {o: i for i, o in enumerate(old)}
    return [sum(1 << new[y] for y in bits(dn[o] & mask)) for o in old], old
def refine(dn, up, col):
    n = len(dn); D = [list(bits(d)) for d in dn]; U = [list(bits(u)) for u in up]
    k = len(set(col))
    while True:
        col = [hash((col[x], hash(tuple(sorted([col[y] for y in D[x]]))), hash(tuple(sorted([col[y] for y in U[x]]))))) for x in range(n)]
        k2 = len(set(col))
        if k2 == k: return col
        k = k2
class P:                                  # poset with cached refined colours
    def __init__(s, dn):
        s.dn = dn; s.n = len(dn); s.up = ups(dn); s.h = heights(dn)
        s.col = refine(dn, s.up, [hash((s.h[x], 7)) for x in range(s.n)])
        s.key = tuple(sorted(s.col))
def isos(p, q, first=False):              # all isomorphisms p -> q, as lists (exact: every map is verified)
    out = []
    def verify(f):
        for x in range(p.n):
            m = 0
            for y in bits(p.dn[x]): m |= 1 << f[y]
            if m != q.dn[f[x]]: return False
        return True
    def rec(cp, cq):
        if sorted(cp) != sorted(cq): return False
        cls = {}
        for x, c in enumerate(cp): cls.setdefault(c, []).append(x)
        big = [v for v in cls.values() if len(v) > 1]
        if not big:
            inv = {c: x for x, c in enumerate(cq)}
            f = [inv[c] for c in cp]
            if verify(f): out.append(f); return first
            return False
        v = min(big, key=len); x = v[0]; c = cp[x]
        a = list(cp); a[x] = hash((c, 'ind')); a = refine(p.dn, p.up, a)
        for y in [y for y in range(q.n) if cq[y] == c]:
            b = list(cq); b[y] = hash((c, 'ind')); b = refine(q.dn, q.up, b)
            if rec(a, b): return True
        return False
    if p.n == q.n and p.key == q.key: rec(p.col, q.col)
    return out
def downsets_of_size(dn, n):              # masks of all n-down-sets, as complements of up-sets with |P|-n elements
    N = len(dn); r = N-n; up = ups(dn); full = (1 << N)-1
    level = {0}
    for _ in range(r):
        nxt = set()
        for R in level:
            for x in range(N):
                if not R >> x & 1 and up[x] & ~R == 0: nxt.add(R | 1 << x)
        level = nxt
    return [full & ~R for R in level]
class Node:
    def __init__(s, members, n):
        s.m = members; s.n = n; s.tests = 0
    def cls(s, dn):
        p = P(dn)
        for i, g in enumerate(s.m):
            if g.key == p.key:
                s.tests += 1
                if isos(p, g, True): return i
        return -1
def node_of(dn, n):
    reps = []; cnt = []; which = []
    for D in downsets_of_size(dn, n):
        p = P(sub(dn, D)[0])
        for i, g in enumerate(reps):
            if isos(p, g, True): cnt[i] += 1; break
        else: reps.append(p); cnt.append(1)
    return reps, cnt
def pasts_into(node, Rdn):                # all I with R + (x above I) in the node: {I}
    r = P(Rdn); res = set()
    for g in node.m:
        for z in range(g.n):
            if g.up[z]: continue
            gz, old = sub(g.dn, ((1 << g.n)-1) & ~(1 << z)); gp = P(gz)
            pos = {o: i for i, o in enumerate(old)}
            for f in isos(gp, r): res.add(sum(1 << f[pos[y]] for y in bits(g.dn[z])))
    return res
def search(node, start, maxsize, h, log):
    n = node.n; states = [start]; classes0 = {node.cls(start)}
    seen_sizes = []
    cur = [(start, frozenset(classes0))]
    for size in range(n+1, maxsize+1):
        reps = []; wit = 0; ncand = 0
        for dn, cl in cur:
            N = len(dn); ht = heights(dn); low = sum(1 << x for x in range(N) if ht[x] < h); full = (1 << N)-1
            assert max(ht) == h
            nl = bin(low).count('1'); assert nl <= n-1, 'low part too large for the enumeration'
            R = low
            for x in range(N):
                if ht[x] == h and bin(R).count('1') < n-1: R |= 1 << x
            assert bin(R).count('1') == n-1
            Rdn, old = sub(dn, R)
            for I0 in pasts_into(node, Rdn):
                I = sum(1 << old[i] for i in bits(I0))
                if I & ~low: continue        # x would have height > h
                ncand += 1
                q = dn+[I]; c = set(cl); ok = True
                for D in downsets_of_size(q, n):
                    if D >> N & 1:
                        k = node.cls(sub(q, D)[0])
                        if k < 0: ok = False; break
                        c.add(k)
                if not ok: continue
                p = P(q)
                if any(isos(p, r, True) for r, _ in reps): continue
                reps.append((p, frozenset(c)))
        wit = sum(len(c) == len(node.m) for _, c in reps)
        log(f'  size {size}: candidates {ncand}, admissible orders up to isomorphism {len(reps)}, of these witnesses {wit}')
        cur = [(p.dn, c) for p, c in reps]
        if wit: return size
    return None
def log(s): print(s, flush=True)
if __name__ == '__main__':
    t = time.time(); mode = sys.argv[1]
    if mode == '135':
        L = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'order139.txt')).read().strip().split('\n'); N = int(L[0]); dn = [0]*N
        for l in L[1:]:
            a, b = l.split(':'); dn[int(a)] = sum(1 << int(y) for y in b.split())
        check_poset(dn); h = heights(dn); log(f'order139.txt: {N} elements, transitive, heights ' + str({k: h.count(k) for k in set(h)}))
        n = 135
        for lv in (134, 135, 136):
            if lv != 135: log(f'  (sanity) number of down-sets of size {lv}: {len(downsets_of_size(dn, lv))}')
        reps, cnt = node_of(dn, n); log(f'n=135: {sum(cnt)} down-sets, {len(reps)} isomorphism classes, multiplicities {cnt}; low counts {[sum(x < 3 for x in g.h) for g in reps]}; |Aut| {[len(isos(g, g)) for g in reps]}')
        node = Node(reps, n)
        order = sorted(range(len(reps)), key=lambda i: (cnt[i], i)); s = int(sys.argv[2]) if len(sys.argv) > 2 else 0
        log(f'exhaustive search from member {order[s]}'); w = search(node, reps[order[s]].dn, 139, 3, log); log(f'smallest witness has {w} elements'); assert w == 139 and len(reps) == 3; log('ALL CHECKS PASSED')
    log(f'time {time.time()-t:.1f}s')
