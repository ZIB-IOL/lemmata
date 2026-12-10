---
title: Superquadratic extension complexity of the spanning tree polytope
---

```{include} ../_generated/provenance/spanning-tree-xc-lower-bound.md
```

:::{note}
This entry formalizes results of the paper *A Superquadratic Lower Bound on the Extension
Complexity of the Spanning Tree Polytope* by Nico Pelleriti and Sebastian Pokutta
[@pelleriti2026superquadratic]: the extension-complexity lower bound (Theorem 1.1), the
uniform cap on positive rectangles of the subtour slack matrix (Theorem 4.1), the
nonnegative-rank lower bound for the full slack matrix (Corollary 5.1), and the sharp
order of the self-scaled bound for the subtour slack matrix (Proposition 6.1).
The numbering follows the arXiv version.
:::

The spanning tree polytope of the complete graph $K_n$ is described by the subtour inequalities
of @edmonds1971matroids and has extended formulations with $O(n^3)$ inequalities
[@martin1991using]. Its extension complexity [](#def-extended-formulations-core-xc) was known to be
at least quadratic, through the dimension, and for formulations that respect the relabeling of the
vertices $\binom n3$ inequalities are necessary ([](#cor-spanning-tree-symmetric-ef-exact-lp), see
@pokutta2026approximate). This entry proves the first superquadratic lower bound for arbitrary
extended formulations, with explicit constants, and shows at the same time that rectangle covering
arguments cannot give more.

## Statements

Throughout, $P_n$ is the spanning tree polytope
[](#def-extended-formulations-core-spanning-tree-polytope) of $K_n$, and the full slack matrix
$M_n$ [](#def-spanning-tree-min-split-matrix) has a row for every subtour inequality
$x(E(S))\le|S|-1$ with $2\le|S|\le n-1$ and for every nonnegativity inequality, and a column for
every spanning tree $T$; the subtour entries are $M_n(S,T)=|S|-1-|E(T)\cap E(S)|$.

```{prf:definition} Explicit bound
:label: def-spanning-tree-xc-lower-bound-explicit-bound

For a natural number $n$ let
$$
\beta(n)\ =\ \Bigl\lfloor\frac1{25}\binom n2\Bigl(\Bigl\lfloor\tfrac14\log_2n\Bigr\rfloor-3\Bigr)\Bigr\rfloor ,
$$
where the inner difference is read as $0$ if it is negative. For $n\to\infty$ this is
$(\tfrac1{200}+o(1))\,n^2\log_2n$.
```

```{prf:theorem} Superquadratic extension complexity, explicit form
:label: thm-spanning-tree-xc-lower-bound-explicit

For every $n\ge2^{20}$, every extended formulation of $P_n$ has at least $\beta(n)$ inequalities:
$\operatorname{xc}(P_n)\ge\beta(n)$.
```

```{prf:theorem} Superquadratic extension complexity
:label: thm-spanning-tree-xc-lower-bound

There is an absolute constant $c>0$ such that $\operatorname{xc}(P_n)\ge\lceil c\,n^2\log n\rceil$
for all sufficiently large $n$.
```

```{prf:lemma} Nonnegative rank and extension complexity
:label: lem-spanning-tree-xc-lower-bound-bridge

For $n\ge3$, the nonnegative rank [](#def-extended-formulations-core-nonneg-rank) of $M_n$ is at
most $\operatorname{xc}(P_n)$.
```

The rank is bounded with a weighted rectangle argument. A *double broom* with spine $a$–$t$–$b$ is
a spanning tree in which the *hubs* $a$ and $b$ are adjacent to the *middle vertex* $t$ and every
other vertex is a leaf of $a$ or of $b$. For $0<p\le\frac1{16}$, the *planted experiment* $\Pi_p$
chooses an ordered triple $(a,b,t)$ of distinct vertices uniformly at random and gives every other
vertex independently one of three labels: $\mathsf P$ (leaf of $a$) with probability $\frac12$,
$\mathsf S$ (leaf of $b$, in the row) with probability $p$, and $\mathsf Q$ (leaf of $b$, not in the
row) with probability $\frac12-p$. It plants the row $S$ consisting of $a$, $b$ and the vertices
with label $\mathsf S$ together with the corresponding double broom $T$; the planted entry has
slack $M_n(S,T)=1$. The *levels* are $p_j=2^{-j}$ for $4\le j\le j_1=\lfloor\frac14\log_2n\rfloor$,
and the weighting is $\mu=\binom n2\sum_j\Pi_{p_j}$, of total mass $\binom n2(j_1-3)$. A *positive
rectangle* is a pair of a set $\mathcal A$ of subtour rows and a set $\mathcal B$ of spanning trees
with $M_n(S,T)>0$ for all $S\in\mathcal A$ and $T\in\mathcal B$.

```{figure} ./images/planted-entry.svg
:name: fig-spanning-tree-xc-lower-bound-planted
:alt: A double broom with spine a, t, b drawn thick: the hubs a and b are joined through the middle vertex t. Four leaves on the left belong to a (label P, probability 1/2). Leaves on the right belong to b: three of them, drawn thick, have label S (probability p) and lie in the row S, which is the shaded box around a, b and these three leaves; the others have label Q (probability 1/2 - p). A rounded frame around a, t, b and all leaves of b marks the large ground X, the vertices without label P.
:width: 100%

A planted entry $(S,T)$ of $\Pi_p$. The vertices with label $\mathsf P$ are leaves of $a$; all
other vertices are leaves of $b$, and those with label $\mathsf S$ form the row $S$ (shaded)
together with the two hubs. Hence $T[S]$ consists of the isolated vertex $a$ and a star at $b$
(thick), and $M_n(S,T)=1$. The large ground $X$ (frame) consists of all vertices without label
$\mathsf P$.
```

```{prf:theorem} Uniform rectangle cap
:label: thm-spanning-tree-xc-lower-bound-cap

For every $n\ge2^{20}$ and every positive rectangle $\mathcal A\times\mathcal B$, the $\mu$-mass of
the planted entries in $\mathcal A\times\mathcal B$ is less than $25$.
```

```{prf:corollary} Superquadratic nonnegative rank
:label: cor-spanning-tree-xc-lower-bound-rank

For every $n\ge2^{20}$, the nonnegative rank of $M_n$ is at least $\beta(n)$.
```

## Proofs

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-bridge)
:nonumber:

The rows of $M_n$ are the slacks of the affine functions $x\mapsto|S|-1-\sum_{e\in E(S)}x_e$ and
$x\mapsto x_e$ at the incidence vectors of the spanning trees, so $M_n$ is a slack matrix
[](#def-extended-formulations-core-slack-matrix) with nonnegative entries. For $n\ge3$ the path
$0-1-\dots-(n-1)$ and its relabeling by the transposition of $0$ and $1$ are spanning trees with
different incidence vectors. The lower bound through slack matrices
[](#thm-extended-formulations-core-slack-lower-bound) applies, and the convex hull of the incidence
vectors is $P_n$.
```

````{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-cap)
:nonumber:

Fix a positive rectangle with row set $\mathcal A$. A planted entry in it must avoid every row of
$\mathcal A$ that is connected in the planted double broom
([](#fig-spanning-tree-xc-lower-bound-zeros)): (Z1) rows containing $a$, $b$ and $t$; (Z2) rows
through $a$ inside the leaves of $a$ together with $t$; and (Z3) rows through $b$ inside the
*large ground* $X$ of all vertices without label $\mathsf P$, with $a$ removed. Apart from $a,b,t$,
the set $X$ is uniformly random at every level, and the vertices with label $\mathsf S$ form a
$2p$-random subset of it.

```{figure} ./images/connected-rows.svg
:name: fig-spanning-tree-xc-lower-bound-zeros
:alt: Three copies of a double broom with spine a, t, b, each with a shaded region. (i) A row containing a, b and t. (ii) A row containing a, inside a, its leaves and t. (iii) A row containing b, inside b, its leaves and t.
:width: 100%

The three kinds of rows $A$ that are connected in a double broom; here $P$ consists of $a$ and its
leaves, and $Q$ of $b$ and its leaves. A positive rectangle that contains the planted entry has no
such row of the planted tree: these are the conditions (Z1)–(Z3).
```

1. *Decoupling.* Given the row and the spine, avoiding the rows on the side of $a$ is a decreasing
   event in the set of leaves of $a$, and avoiding the rows inside $X$ is an increasing one. By
   Harris' inequality [@harris1960lower] the two events may be evaluated on two independent copies
   of the leaf set. This gives a second, independent *small ground* $G$
   ([](#fig-spanning-tree-xc-lower-bound-grounds)).

   ```{figure} ./images/two-grounds.svg
   :name: fig-spanning-tree-xc-lower-bound-grounds
   :alt: Two overlapping ellipses: the small ground G on the left and the large ground X on the right. The vertex a lies in X but not in G; t and b lie in both. A shaded region in the overlap U = G ∩ X contains the rest Y = S \ {a} of the row. Two outlined curves mark rows that a capture must avoid: one through a inside {a} ∪ (G \ Y), forbidden by (Z2), and one through b inside X \ {a}, forbidden by (Z3).
   :width: 75%

   The two grounds after decoupling. The small ground $G$ consists of $b$, $t$, the vertices with
   label $\mathsf S$ and one copy of the leaves of $a$; the large ground $X$ consists of all vertices
   outside the other copy. The first hub $a$ lies in $X\setminus G$, and the rest $Y=S\setminus\{a\}$
   of the row lies in $U=G\cap X$. A capture requires that $\mathcal A$ has no row through $a$ inside
   $\{a\}\cup(G\setminus Y)$ (condition (Z2)) and no row through $b$ inside $X\setminus\{a\}$
   (condition (Z3)); the outlined curves indicate such forbidden rows.
   ```
2. *Implications on the large ground.* Let $D_b(X)$ be the set of vertices other than $b$ that lie
   in every row of $\mathcal A$ through $b$ inside $X$, and $E_b(X)$ the set of vertices of $X$ in
   no such row. On a captured entry, $a\in D_b(X)\subseteq S$, $t\in E_b(X)$ and
   $S\cap E_b(X)=\emptyset$. These sets do not depend on the level
   ([](#fig-spanning-tree-xc-lower-bound-implications)).

   ```{figure} ./images/implications.svg
   :name: fig-spanning-tree-xc-lower-bound-implications
   :alt: A frame X containing several vertices and three shaded ellipses, the rows through b inside X. The vertices b and a lie in all three ellipses; their common part other than b is D_b(X), which contains a. The vertex t lies in none of the ellipses and belongs to E_b(X).
   :width: 55%

   Implications on the large ground. The shaded sets are the rows of $\mathcal A$ through $b$ inside
   $X$, one of which is the planted row $S$. Their common elements other than $b$ form $D_b(X)$, which
   must contain the first hub $a$; the vertices of $X$ in none of them form $E_b(X)$, which must
   contain $t$. Both sets depend only on $X$ and $b$, not on the level.
   ```
3. *Links on the small ground.* For a fixed first hub, the rows that pass the test on the side of
   $a$ form an intersecting family on $G\cap X$. Call the *link density* of a second hub $b$ the
   probability, for a $q$-random set avoiding $E_b(X)$, of forming such a row together with $b$;
   here $q\le4p$. Two links are cross-intersecting after projection to a common ground, and
   cross-intersecting families satisfy $\mu_q(\mathcal P)\mu_q(\mathcal Q)\le(q/(1-q))^2$. Hence at
   most one hub has link density above $3q$.
4. *Regular hubs.* Call $b$ regular if $|D_b(X)|\ge2$, or if its link density is at most $3q$. In
   the first case the second implied label must lie in the row; in the second case the link is
   sparse. Either way, with $e=|E_b(X)|$ and $x=|X|$, the probability of a capture with a regular
   hub, given $X$ and $b$, is at most
   $$
   \frac{6\cdot2p\cdot e\,(1-2p)^{e-1}}{(x-1)(x-2)} .
   $$
   Since $e$ does not depend on the level and $y\,e(1-y)^{e-1}\le2\bigl((1-\tfrac y2)^e-(1-y)^e\bigr)$,
   the sum over the dyadic levels telescopes to at most $12/((x-1)(x-2))$, whose mean is at most
   $48/((n-1)(n-2))$ ([](#fig-spanning-tree-xc-lower-bound-levels)).

   ```{figure} ./images/dyadic-levels.svg
   :name: fig-spanning-tree-xc-lower-bound-levels
   :alt: A plot over the level index i from 1 to 12 of the kernel e y (1-y)^(e-1) at y = 2^(-i), for e = 8, 64 and 512. Each curve is a bump of height about 0.37 centred at i = log2 e (at 3, 6 and 9) and close to zero elsewhere.
   :width: 90%

   The kernel $e\,y(1-y)^{e-1}$ at the dyadic densities $y=2^{-i}$, for three values of $e=|E_b(X)|$.
   For each $e$ the kernel is of constant order only for $y\approx1/e$, and its sum over all $i$ is at
   most $2$. A rectangle is therefore effective at essentially one scale, while the planted entries
   spread their mass evenly over $\Theta(\log n)$ scales.
   ```
5. *Exceptional hubs.* Otherwise $D_b(X)=\{a\}$ and the link of $b$ is dense. The pairs $\{v,w\}$
   with $D_v(X)=\{w\}$ form a graph on $X$. A row respects $m$ disjoint such implications with
   probability at most $e^{-7pm/4}$, so a maximum matching of this graph has $O(\log n/p)$ edges or
   captures are negligible; its endpoints cover all edges. Hence $a$ or $b$ lies in a set of
   $O(\log n/p)$ vertices, and by step 3 there is at most one exceptional $b$ for each $a$. This
   contributes $O(\log n/(p^2n^3))$ per level ([](#fig-spanning-tree-xc-lower-bound-cover)).

   ```{figure} ./images/implication-graph.svg
   :name: fig-spanning-tree-xc-lower-bound-cover
   :alt: Three small examples of directed graphs on vertices of X. An arrow from v to w means D_v(X) = {w}. Matching edges are drawn thick, and their endpoints, the set C(X), are circled; every arrow has an endpoint in C(X).
   :width: 85%

   The graph of the implications with a single implied label: an arrow $v\to w$ means
   $D_v(X)=\{w\}$. A maximum matching is drawn thick, and its endpoints are circled; every arrow has
   an endpoint among them. A row inside $X$ must be closed under all arrows. If the matching is large
   this is unlikely; otherwise its endpoints are few, and an exceptional pair of hubs must use one of
   them.
   ```

Multiplying by $\binom n2$ and summing gives at most
$24n/(n-2)+50\sqrt n\ln n/(n-2)+o(1)<25$ for $n\ge2^{20}$.
````

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-rank)
:nonumber:

The supports of the rank-one terms of a nonnegative factorization of $M_n$, restricted to the
subtour rows, are positive rectangles that cover all planted entries. By
[](#thm-spanning-tree-xc-lower-bound-cap) each of them carries mass at most $25$, while the total
mass is $\binom n2(\lfloor\frac14\log_2n\rfloor-3)$; this is the weighted covering bound
[](#thm-extended-formulations-core-weighted-cover) in the language of factorizations.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-explicit) and [](#thm-spanning-tree-xc-lower-bound)
:nonumber:

Combine [](#cor-spanning-tree-xc-lower-bound-rank) with
[](#lem-spanning-tree-xc-lower-bound-bridge).
```

## Binomial moments

The proof of the cap in the accompanying manuscript averages over the sizes of random sets with the
following elementary estimates. The formal proof counts the outcomes of the experiments directly
and does not need them; they are formalized separately.

```{prf:lemma} Binomial moments
:label: lem-spanning-tree-xc-lower-bound-binomial

Let $Z$ be a binomial random variable with parameters $N$ and $\gamma$, where $0<\gamma\le1$, and
let $s\in\mathbb R$. Then $\mathbb E[s^Z]=(1-\gamma+\gamma s)^N$,
$$
\mathbb E\Bigl[\frac1{(Z+1)(Z+2)}\Bigr]\le\frac1{(N+1)(N+2)\,\gamma^2}
\qquad\text{and}\qquad
\mathbb E\Bigl[\frac1{(Z+1)(Z+2)(Z+3)}\Bigr]\le\frac1{(N+1)(N+2)(N+3)\,\gamma^3} .
$$
```

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-binomial)
:nonumber:

The first identity is the binomial theorem. For the second,
$\binom Nk\frac1{(k+1)(k+2)}=\binom{N+2}{k+2}\frac1{(N+1)(N+2)}$, so the expectation equals
$\frac1{(N+1)(N+2)\gamma^2}\sum_{k=0}^N\binom{N+2}{k+2}\gamma^{k+2}(1-\gamma)^{N-k}$, and the sum
consists of terms of the binomial expansion of $(\gamma+(1-\gamma))^{N+2}=1$. The third bound is
analogous.
```

## The self-scaled bound

The self-scaled bound $\tau_+$ [](#def-extended-formulations-core-self-scaled) of
@fawzi2015self takes the values of the entries into account, unlike the rectangle covering
number. For the subtour slack matrix it has the same order.

```{prf:definition} Subtour slack matrix
:label: def-spanning-tree-xc-lower-bound-subtour-matrix

The *subtour slack matrix* $M_n^\circ$ is the subtour part of $M_n$: it has a row for every subtour
inequality, $2\le|S|\le n-1$, a column for every spanning tree $T$, and the entries
$M_n^\circ(S,T)=|S|-1-|E(T)\cap E(S)|$.
```

```{prf:theorem} The self-scaled bound, upper bound
:label: thm-spanning-tree-xc-lower-bound-self-scaled-upper

For every $n\ge2$,
$$
\tau_+(M_n^\circ)\ \le\ n(n-1)\,H_{n-2} ,
$$
where $H_k=\sum_{d=1}^k\frac1d$ is the $k$-th harmonic number.
```

```{prf:theorem} The self-scaled bound, lower bound
:label: thm-spanning-tree-xc-lower-bound-self-scaled-lower

For every $n\ge2^{20}$,
$$
\tau_+(M_n^\circ)\ \ge\ \frac1{25}\binom n2\Bigl(\Bigl\lfloor\tfrac14\log_2n\Bigr\rfloor-3\Bigr) .
$$
```

```{prf:corollary} The self-scaled bound is of order n² log n
:label: cor-spanning-tree-xc-lower-bound-self-scaled

There are absolute constants $0<c\le C$ such that
$c\,n^2\log n\le\tau_+(M_n^\circ)\le C\,n^2\log n$ for all sufficiently large $n$.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-self-scaled-upper) and [](#thm-spanning-tree-xc-lower-bound-self-scaled-lower)
:nonumber:

The lower bound is the weighted bound [](#thm-extended-formulations-core-self-scaled-weighted)
for the planted entries with the weights $\mu$: every positive rectangle captures mass less than
$25$ [](#thm-spanning-tree-xc-lower-bound-cap), and the total mass is
$\binom n2(\lfloor\frac14\log_2n\rfloor-3)$.

For the upper bound, root a tree $T$ at a vertex $o\in S$. Then $M_n(S,T)$ is the number of
$j\in S\setminus\{o\}$ whose neighbor $p_o(j)$ on the path to $o$ lies outside $S$. For $o\ne j$
and a nonempty mask $D$ that avoids $o$ and $j$, the rows $S\ni o,j$ with $S\cap D=\emptyset$ and
the trees with $p_o(j)\in D$ form a rectangle on which $M_n\ge1$; its indicator matrix is a
dominated rank-one term, with the weight $1/(|D|\binom{n-1}{|D|})$. If $p_o(j)\notin S$, the masks
that count it are $D=\{p_o(j)\}\cup D'$ with $D'\subseteq[n]\setminus(S\cup\{p_o(j)\})$, of total
weight
$$
\sum_{d=0}^{m}\binom md\frac1{(d+1)\binom{n-1}{d+1}}\ =\ \frac1{|S|},\qquad m=n-1-|S| ,
$$
so the sum over the roots $o\in S$ gives $M_n(S,T)$ exactly. The masks of one pair $(o,j)$ have
total weight $\sum_{d=1}^{n-2}\binom{n-2}d\big/\bigl(d\binom{n-1}d\bigr)\le H_{n-2}$. The weight
$1/(d\binom{n-1}d)=\int_0^1s^{d-1}(1-s)^{n-1-d}\,ds$ is that of a mask in which every vertex other
than $o$ and $j$ lies independently with probability $s$, averaged with the density $(1-s)/s$.
```

The weights $1/(d\binom{n-1}d)$ and the identity for their sums appear in the lower bound of
Aprile and Cslovjecsek on the size of class covers [@aprile2018some, Theorem 3.26]. Kaibel and
Averkov used class covers to cover the support of $M_n^\circ$ by $O(n^2\log n)$ rectangles
[@aprile2018some, Theorem 3.29]; the rectangles of the proof above are contained in theirs.

## Remarks

The support of $M_n$ can be covered by $O(n^2\log n)$ positive rectangles
[@khoshkhah2018combinatorial], so the rectangle covering number, and the fractional one, are of
order $n^2\log n$, and every argument based only on the support of the slack matrix stops at this
order. Aprile noted that this leaves room for an $\Omega(n^2\log n)$ lower bound by
rectangle covering [@aprile2018some, Section 3.6]. By [](#cor-spanning-tree-xc-lower-bound-self-scaled) the same holds for the self-scaled
bound, which also sees the values of the entries. The levels cannot go below density $n^{-1/2}$: for $m$ disjoint pairs of vertices, the rows
that contain exactly one pair and no other vertex of the pairs form a positive rectangle that
captures mass of order $1/(np^2)$ at density $p\approx1/m$.

## Formalization

The statements are in `Statement.lean`, stated with the extension complexity and the spanning tree
polytope of the core entry and the full slack matrix of the entry on the nonnegative rank of the
spanning-tree slack matrix. `Bridge.lean` proves [](#lem-spanning-tree-xc-lower-bound-bridge). The
directory `Cap/` contains the proof of the uniform cap, ported to this archive from a stand-alone
formalization: the product witness and its total mass (`Witness.lean`, `Levels.lean`), the
decoupling (`Bias.lean`, `Plant.lean`), the bound for regular hubs (`RegularTotal.lean`), the link
lemma (`CrossBiased.lean`, `DenseLink.lean`), the exceptional hubs (`ExceptionalCover.lean`,
`Charges.lean`) and the assembly (`FullLower.lean`). The directory `Proof/` contains four files
shared with the first, longer formalization of the bound: the weighted rank bound, the planted
tree, and the matching lemma.

```{literalinclude} ../../lean/Lemmata/SpanningTreeXcLowerBound/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/spanning-tree-xc-lower-bound.md
```
