import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from independent_brute import *
t = time.time()
# 1. text of the proof of Theorem 1: blocks, table, centre, (i), (ii), order139.txt = X + W0
sq = {x*x % 19 for x in range(1, 19)}; assert sq == {1,4,5,6,7,9,11,16,17} and 18 not in sq and 7**3 % 19 == 1 and 49 % 19 == 11
D = lambda c, s: frozenset((c+s*w) % 19 for w in (1, 7, 11))
four = {D(c, s) | {c}: c for c in range(19) for s in sq}; three = {D(c, s) for c in range(19) for s in range(1, 19) if s not in sq}
Atri = {S-{c} for S, c in four.items()}; bad = {frozenset(q) for S, c in four.items() for q in combinations(S, 3) if c in q}
assert (len(four), len(three), len(Atri), len(bad)) == (57, 57, 57, 171) and not (Atri & bad or Atri & three or bad & three)
Y = set(four) | three
assert all(sum(v in S for S in Y) == 21 for v in range(19)) and all(sum(v in S and w in S for S in Y) == 3 and sum(v in S and w in S for S in three) == 1 for v, w in combinations(range(19), 2))
tab = [((0,1,12),(1,8,12),(1,2,8,12),1),((0,2,16),(1,2,8),(1,2,8,12),1),((0,3,5),(0,1,3),(0,1,3,8),3),((0,4,10),(4,8,10),(4,8,10,13),4),((0,6,15),(0,8,15),(0,8,9,15),8),((0,9,13),(0,8,9),(0,8,9,15),8),((0,11,18),(0,1,11),(0,1,7,11),0),((0,14,17),(8,14,17),(8,12,14,17),8)]
A0 = frozenset((0,1,8)); orb = set()
for c, b, f, z in tab:
    c, b, f = map(frozenset, (c, b, f)); assert c in three and b in bad and b < f and four[f] == z and z in b and b <= A0 | c
    for _ in range(3): orb.add(c); c = frozenset((7*x+1) % 19 for x in c)
assert A0 in Atri and orb == {c for c in three if c & A0} and len(orb) == 24
for k in (3, 4, 5):
    for W in combinations(range(19), k):
        s = {frozenset(q) for q in combinations(W, 3)}; assert not (s & Atri and s & three and not s & bad)
W0 = (1,7,11,2,3,14); s = {frozenset(q) for q in combinations(W0, 3)}; assert len(s & Atri) == 1 and len(s & three) == 1 and not s & bad
def third(S, x): return frozenset(next(iter(R-{x, y})) for y in S-{x} for R in three if x in R and y in R)
for S, c in four.items(): assert [x for x in S if third(S, x) in Y] == [c]
S = frozenset((0,1,7,11)); assert third(S, 0) == {12,8,18} and third(S, 1) == {12,16,5} and frozenset((12,16,3)) in three
L = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'order139.txt')).read().strip().split('\n')[1:]; dn = [set(map(int, l.split(':')[1].split())) for l in L]
assert {frozenset(d) for d in dn[19:133]} == Y and all(not d for d in dn[:19])
tops = [[v for v in range(19) if {i for i in range(19, 133) if i not in d} == {i for i in range(19, 133) if v in dn[i]} and set(range(19)) <= d] for d in dn[133:]]
log(f'Theorem 1: blocks, degrees, table, (i), (ii), centre rule all correct; order139.txt = X + tops {tops}')
# 2. Three classes for k=3 (and the analogue with k-2 copies of the space for k=4,5): circuits/independent sets among all m-subsets of M_* (linear algebra over F_2)
for k, m in ((3,3),(3,5),(4,3),(4,4),(5,3)):
    e = (k-1)*(m-1); b = iter(range(e)); M = []
    for j in range(k-1):
        f = [1 << next(b) for _ in range(m-1)]; t0 = 0
        for a in f: t0 ^= a
        M += [(a, 0) for a in f]+[(t0, (1 << j)-1)]
    types = {}
    for sub_ in combinations(M, m):
        rel = []
        for q in range(1, m+1):
            for c in combinations(sub_, q):
                f = z = 0
                for a, x in c: f ^= a; z ^= x
                if f == 0: rel.append((q, bin(z).count('1')))
        assert all(q == m for q, _ in rel) and len(rel) <= 1
        types[tuple(rel)] = types.get(tuple(rel), 0)+1
    assert len(types) == k; log(f'm-subsets k={k} m={m}: {sum(types.values())} down-sets, types {types}')
# 3. Lemma 3 on an example: 1 + (family r=2)
dn, n = family(2); d1 = [0]+[(d << 1) | 1 for d in dn]; reps, cnt = node_of(d1, n+1); node = Node(reps, n+1)
i = min(range(len(reps)), key=lambda i: cnt[i]); log(f'least element added: level {n+1}, k={len(reps)}'); w = brute(node, reps[i].dn, n+3, log); log(f' smallest witness {w} = level + 2'); assert w == n+3
log(f'time {time.time()-t:.1f}s'); log('ALL CHECKS PASSED')
