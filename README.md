# Three-element covtree nodes with no witness of size n+3

**Arhan Canli** (Quantavane). Preprint, December 2026, version 1.0: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

Covtree is a tree for growing causal sets without labels. A *node* at level n is a set of k unlabelled orders of size n that is exactly the set of n-element down-sets of some finite order, a *witness*.
How large must the smallest witness be? Gutzeit, Shaban, Yeats and Zalel ([arXiv 2605.00622](https://arxiv.org/abs/2605.00622)) suspect that n+3 elements suffice for k = 3, and mention n+3k-3 as a hope for general k.

**What was known for k ≥ 4.** The general hope was refuted publicly on 7 November 2026 by the GitHub user ElonSG, for k = 4, with three disjoint stars:
[issue 27788 of the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/issues/27788). The same idea works for every fixed k ≥ 4 and gives, for large even n, an excess over n of at least n/2+1. The paper repeats the short argument with credit. The issue does not treat k = 3.

**New here: k = 3.**

1. There is an explicit node at level n = 135 whose smallest witness has 139 = n+4 elements ([`programs/order139.txt`](programs/order139.txt)). So the bound n+3 fails at every level n ≥ 135.
2. No bound n+c with a constant c holds for k = 3. For each r ≥ 2 there is a three-element node at level n = 3·8^(r-1)+2r-3 whose smallest witness has exactly n+r elements.

| level n | 25 | 135 | 195 | 1541 | 12295 |
|---|---|---|---|---|---|
| smallest witness | 27 | 139 | 198 | 1545 | 12300 |

**What stays open.** For k = 3 the largest excess lies between about (1/3)·log₂ n (here) and (n+3)/2 (Gutzeit et al.). The level 135 is the smallest we found, not shown to be the smallest possible.

If you know earlier work on k = 3, please open an issue and it will be credited.

## Programs
Two separately written sets of programs, all exact; see [`programs/README.txt`](programs/README.txt). One of them finds the smallest witness of the level-135 node by an exhaustive search that uses neither the geometry nor the lemmas of the paper.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
