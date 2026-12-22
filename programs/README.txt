Programs for "Three-element covtree nodes with no witness of size n+3" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-covtree-witnesses

Python 3 (standard library; only family_exact.py also needs numpy) and a C compiler. Run from the main folder of the repository. All tests are
exact. Each program needs less than 50 MB and ends with ALL CHECKS PASSED; the last lines printed on 22 December 2026 are given below.

order139.txt   the order Q of Theorem 1: first line 139, then "element: all elements below it". 0-18 are the points p_v of F_19, 19-75 the
               four-blocks, 76-132 the three-blocks, 133-138 the elements u_v for v = 1, 7, 11, 2, 3, 14.

First set
1. python3 programs/blocks135.py
   Theorem 1: blocks, degrees, checks (i) and (ii), the table, the centre rule, the 17 down-sets with 135 elements. Writes order139.txt.
     |X|=133 n=135 |Q|=139; up-sets of size 4: 17, by number of tops removed {4: 15, 3: 2}
     ALL CHECKS PASSED
2. cc -O2 -o programs/classify135 programs/classify135.c && ./programs/classify135
   Theorem 1 with a general isomorphism test (order_iso.h): for each set W of 2 to 5 points, all 135-element down-sets of X+W.
     |W|=5: 11628 sets, classes met: mask f, sets with exactly the classes of Q: 0
     isomorphism classes met in total 4, search nodes 1248
     ALL CHECKS PASSED
3. python3 programs/family_exact.py 2 3 4
   Theorem 2 for r = 2, 3, 4: all n-down-sets of the witness, with explicit isomorphisms, and no smaller overlap of the two circuits.
     r=4 m=7 e=9 |X|=1534 n=1541 |Q|=1545 n-down-sets=330 types={'B': 328, 'A': 1, 'C': 1}
     overlap r'=3: 169688 candidates C', admissible: 0
     ALL CHECKS PASSED
4. cc -O2 -o programs/family_brute programs/family_brute.c && ./programs/family_brute 2 && ./programs/family_brute 3
   Theorem 2 with the general isomorphism test; for r = 2 all 17931 orders with 26 elements that contain the member of type 0 as a down-set.
     type 0 is class 2; one-element extensions of it: 17931; with all n-down-sets in the node: 1 class 1, 2 classes 8, 3 classes 0; witnesses with n+1 elements: 0
     ALL CHECKS PASSED
     r=3 n=195 |Q|=198 classes of n-down-sets=3 search nodes=4949
     ALL CHECKS PASSED

Second set, written separately from the definitions, no code in common with the first set
5. python3 programs/independent_search.py 135 0      (also with 1 and 2 instead of 0: start from another member; up to 15 seconds)
   Reads order139.txt, finds its 135-element down-sets, then builds all possible witnesses upwards from one member.
     size 138: candidates 54, admissible orders up to isomorphism 1, of these witnesses 0
     size 139: candidates 18, admissible orders up to isomorphism 1, of these witnesses 1
     smallest witness has 139 elements
     ALL CHECKS PASSED
6. python3 programs/independent_brute.py r2 1        (also: r3, stars)
   r2: Theorem 2, r = 2, no assumption on the height: smallest witness 27. r3: the three classes at level 195.
   stars: the disjoint stars of Section 2 (idea: ElonSG, issue 27788 of the-omega-institute/trureturing): smallest witness 7 (r = 1), 10 (r = 2) for k = 4.
     ALL CHECKS PASSED   (each)
7. python3 programs/independent_text.py
   The table and the hand computations in the proof of Theorem 1, the classes in the proof of Theorem 2, and one example for the lemma on least elements.
     smallest witness 28 = level + 2
     ALL CHECKS PASSED

The programs check finitely many cases. The statements for all n and r are proved in the paper.
