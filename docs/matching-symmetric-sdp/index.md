---
title: "The matching problem has no small symmetric SDP [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/matching-symmetric-sdp.md
```

:::{note}
This entry formalizes results of the paper *The matching problem has no small symmetric SDP* by
Gábor Braun, Jonah Brown-Cohen, Arefin Huq, Sebastian Pokutta, Prasad Raghavendra, Aurko Roy,
Benjamin Weitz and Daniel Zink [@braun2017matching]: the lemma on even permutations between
perfect matchings (Lemma 3.1), the proposition that the functions of a small symmetric set of
functions on perfect matchings are juntas (Proposition 3.3), the first step of the proof of
the main theorem, which combines the proposition with the sum of squares lemma (Lemma 2.3),
the theorem on low-degree derivations in the ideal of the perfect matchings (Theorem 3.9) with
the lemmas it rests on (Lemmas 3.7 and 3.8), and the main theorem (Theorem 3.10); and the
part on the traveling salesperson problem: the theorem that sum of squares relaxations are
optimal among symmetric SDPs (Theorem 4.1), with the proposition on juntas (Proposition 4.2),
the lemma on the doubled instance (Lemma 4.3) and the theorem on low-degree derivations in the
ideal of the tours (Theorem 4.4, with Corollary 4.8 and Lemma 4.9). The proof of the main
theorem on matchings uses a lower bound of Grigoriev on the degree of Positivstellensatz calculus
refutations (Theorem 3.11), which is not formalized: the main theorem is stated with this bound
as a hypothesis, and the reduction to it without any hypothesis. The
framework of symmetric SDP formulations (Definition 2.2) and Lemma 2.3 are part of the entry
[Extended formulations: the core](../extended-formulations-core/index.md), and the theorem on
subgroups of small index (Lemma 3.2) is proved in the entry
[Subgroups of small index in the symmetric and alternating groups](../small-index-subgroups/index.md).
Numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Lemma 3.2 and Proposition 3.3.** Both are stated for all $k \lt n/2$. Lemma 3.2 quotes the
theorem of Dixon and Mortimer on subgroups $G$ of $A_n$ with $|A_n : G| \lt \binom{n}{k}$ with
one conclusion, that $G$ contains $A([n] \setminus W)$ for an invariant set $W$ with
$|W| \lt k$. The theorem has a second alternative, groups that preserve a partition into two
halves, and without it the lemma fails for $k$ close to $n/2$. So does the proposition. Let
$n = 10$ and $k = 4$, and for a set $B$ of five vertices let $h_B(M)$ be the number of edges of
the perfect matching $M$ inside $B$. Then $h_B = h_{[n] \setminus B}$, so these functions form
an $A_n$-symmetric set of $126 \lt \binom{10}{4} = 210$ functions. None of them depends only on
the edges inside a set $W$ of at most three vertices: there is a perfect matching $M$ whose
edges all join $B$ to its complement and none of which lies inside $W$; at least two of its
five edges, say $b_1 c_1$ and $b_2 c_2$, do not meet $W$; and replacing them by $b_1 b_2$ and
$c_1 c_2$ changes $h_B$ from $0$ to $1$ and no edge inside $W$. The stabilizer of $h_B$ is a
counterexample to the lemma. The proof of the main theorem uses both statements for
$k = \lceil \beta n \rceil$ with a small constant $\beta$, where they hold, so nothing else is
affected. Here they are proved for $4k \le n$.

**The constraints $\mathcal{Q}_n$.** The products $x_{ij} x_{ik}$ and $x_{ij} x_{kj}$ are listed
for all $i, j, k \in [n]$. For $j = k$ the first is $x_{ij}^2$, and together with
$x_{ij}^2 - x_{ij}$ this puts every variable into the ideal, so the constraints as printed have
no common zero. They are meant, and taken here, for $j \ne k$ and for $i \ne k$, as in the
matching constraints.

**The action on tours.** The paper lets $A_n$ act on the tours by composition from the left,
$(\sigma_1 \cdot \sigma_2)(i) = \sigma_1(\sigma_2(i))$, where $\sigma(i)$ is the position of the
vertex $i$. This permutes the positions, and a general permutation of the positions is not a
symmetry of the problem, since the value of a tour depends on which positions are consecutive.
The symmetries are the permutations of the vertices, which act by
$\sigma \mapsto \sigma \circ g^{-1}$. Proposition 4.2 and its proof are about this
action: a permutation that fixes the vertices of $W$ does not change their positions.

**Theorem 4.1.** The statement has the level $2k - 1$. The proof represents the functions
$h_j$ by polynomials $p$ of degree $k$ and applies Theorem 4.4 to them. The theorem has to be
applied to the identity $\operatorname{val} - \min / \rho - \sum_j p_j^2 - \mu$, which has
degree $2k$, and then gives the level $4k - 1$. For matchings the corresponding step works with
polynomials of degree $k/2$, since a matching has at most $k/2$ edges inside $k$ vertices; the
polynomials that describe the positions of $k$ vertices have degree $k$. So the argument proves
the theorem with a level of order $4k$, in accordance with the abstract of the paper, which
speaks of $O(k)$ rounds. Here the level is $4k - 5$, for juntas of fewer than $k$ vertices.
The size is bounded by $\sqrt{\binom{n}{k}} - 1$ in the statement and by
$\sqrt{\binom{2n}{k}} - 1$ in the introduction and in the proof; the proof gives the second.

**Proof of Corollary 4.8.** The proof computes
$\sum_{\sigma \in S_n} \sigma x_M = (n - k)! \sum_{|M'| = k} x_{M'}$ and concludes that the sum
is congruent to $(n - k)! \binom{n}{k}$. The permutations move the vertices only, so the sum
runs over the partial matchings $M'$ with the same positions as $M$, and the constant is
$(n - k)!$. For $n = 2$ and $M = \{(1, 1)\}$ the sum is $x_{11} + x_{21}$, which is $1$ on both
tours, not $2$. The corollary is not affected.

**Proof of Theorem 4.4.** The coefficient $L'_{bv}$ is a polynomial for the vertices other than
$a$, $u$ and the positions other than $b$, $v$. The proof calls this instance
$\mathcal{Q}_{n-4}$, on the graph $K_n \setminus \{a, b, u, v\}$, and applies Lemma 4.9 twice;
these are the words of the proof of Theorem 3.9. Here the instance has $n - 2$ vertices and
$n - 2$ positions, with different names on the two sides, so the induction needs the theorem for
a set of vertices and a set of positions that are not the same set. What is needed is
$L'_{bv} x_{ab} x_{uv} \in D_{2d-1}$, which is one application of Lemma 4.9 with the cells
$(a, b)$, $(u, v)$ in place of $(a, b)$, $(b, a)$; two applications of the lemma as stated would
give the degree $2d + 1$. The theorem is not affected. Here it is proved for a set of vertices
and a set of positions of the same size, and the lemma is stated for one new cell.
:::

A semidefinite program is symmetric if the symmetries of the problem act on it by permuting
the rows and columns of its matrices. For the matching problem, the symmetries are the
permutations of the vertices. The paper shows that no symmetric SDP of subexponential size
approximates the perfect matching problem within a factor $1 - \varepsilon/(n-1)$. This is the
semidefinite counterpart of the theorem of @yannakakis1991expressing for symmetric linear
programs, and it shows that the size of the known symmetric SDP for matching, which comes from
the sum of squares hierarchy, cannot be improved much by other symmetric SDPs.

The proof has three steps. A symmetric SDP formulation of size $d$ yields a set of at most
$\binom{d+1}{2}$ functions on the feasible solutions, invariant under the group, such that the
slack of every objective function is a sum of squares of functions in its span. This is
Lemma 2.3 of the paper, and it holds for every problem; it is proved in the core. For the
matching problem and the alternating group, the functions of a small invariant set are juntas:
each depends only on the edges of the matching inside a small set of vertices. So the slack has
a sum of squares certificate of low degree. The third step shows that the slack of an odd set
has no such certificate; it rests on a theorem on low-degree derivations in the ideal of the
perfect matchings (Theorem 3.9) and on a degree lower bound of Grigoriev [@grigoriev2001linear].
This entry covers all steps of the paper. The bound of Grigoriev enters as a hypothesis.

The second result of the paper uses the first two steps and the analogue of Theorem 3.9 for
tours, without a degree lower bound: a small symmetric SDP for the metric traveling salesperson
problem on $2n$ vertices shows that a sum of squares relaxation of low level is as good on $n$
vertices. It is proved here without hypothesis, with the level $4k - 5$ where the paper states
$2k - 1$; see the errata.

## The perfect matching problem

Let $V$ be a set of $n$ vertices, $n$ even. The feasible solutions are the perfect matchings of
the complete graph on $V$; a perfect matching is given by the involution $\mu$ without fixed
points that sends every vertex to its partner, as in the core. In the paper the objective
functions are $f_F(M) = |M \cap F|$ for all sets $F$ of edges, with the guarantees
$\tilde{S}(f) = \max f$ and $\tilde{C}(f) = \max f + \varepsilon/2$ for a fixed
$0 \le \varepsilon \lt 1$. The proof needs only the sets $F = E[U]$ of the edges inside a set
$U$ of odd size, for which $f_U(M) = |E[U] \cap M|$ has the maximum $(|U| - 1)/2$, and these are
the objective functions here.

```{prf:definition} The action on perfect matchings
:label: def-matching-symmetric-sdp-matching-action
:nonumber:

A permutation $\sigma$ of the vertices maps the perfect matching $M$ to the perfect matching
$\sigma M$ with the edges $\{\sigma(u), \sigma(v)\}$ for the edges $\{u, v\}$ of $M$. For the
involutions, $\sigma \cdot \mu = \sigma \circ \mu \circ \sigma^{-1}$.
```

```{prf:definition} The action on odd sets
:label: def-matching-symmetric-sdp-odd-set-action
:nonumber:

A permutation $\sigma$ of the vertices maps a set $U$ of odd size to its image $\sigma(U)$.
```

Then $f_{\sigma U}(\sigma M) = f_U(M)$, and the guarantees depend only on $|U|$. The alternating
group $A_n$ acts on both sets as a subgroup of the symmetric group.

```{prf:definition} Symmetric SDP formulation of the matching problem
:label: def-matching-symmetric-sdp-symmetric-matching-sdp
:nonumber:

An *$A_n$-symmetric SDP formulation of the perfect matching problem with the guarantee
$\max f + \varepsilon/2$* is a symmetric SDP formulation, for the group $A_n$ and in the sense
of the core, of the maximization problem with the perfect matchings as solutions, the sets $U$
of odd size as instances, the values $|E[U] \cap M|$, the completeness guarantee
$(|U| - 1 + \varepsilon)/2$ and the soundness guarantee $(|U| - 1)/2$.
```

So there are a spectrahedron $\{x \in L : P(x) \succeq 0\}$ with matrices indexed by a set $K$
on which $A_n$ acts, a point $p_M$ of it for every perfect matching, and an affine function
$w_U$ for every odd set with $w_U(p_M) = |E[U] \cap M|$ and
$w_U \le (|U| - 1 + \varepsilon)/2$ on the spectrahedron, and $A_n$ acts on the space by affine
maps that permute rows and columns of $P$ and are compatible with the points and the functions.
The size of the formulation is $d = |K|$.

## Matchings with the same edges inside a set

```{prf:definition} The same edges inside a set
:label: def-matching-symmetric-sdp-agree
:nonumber:

Two perfect matchings $M_1$ and $M_2$ have *the same edges inside* a set $W$ of vertices if
$M_1 \cap E[W] = M_2 \cap E[W]$: every vertex of $W$ whose partner in one of the two matchings
lies in $W$ has the same partner in both.
```

```{prf:lemma} Even permutations between matchings
:label: lem-matching-symmetric-sdp-even-permutation
:enumerator: 3.1

Let $M_1$ and $M_2$ be perfect matchings of the complete graph on $n$ vertices with the same
edges inside a set $W$ with $|W| \lt n/2$. Then there is an even permutation $\sigma$ that
fixes every vertex of $W$ and maps $M_1$ to $M_2$.
```

Suppose that the matchings differ. Then they differ at a vertex $v$ whose partners $a$ in $M_1$
and $b$ in $M_2$ both lie outside $W$: if they differ at a vertex of $W$, its two partners lie
outside $W$, since the edges inside $W$ are the same; and if they differ at a vertex $u$ outside
$W$ with a partner $w$ in $W$, they differ at $w$. The transposition $(a\ b)$ fixes $W$
pointwise, and it maps $M_1$ to a matching that contains the edge $\{v, b\}$ of $M_2$ and still
contains every edge that $M_1$ and $M_2$ had in common. So after finitely many such
transpositions the matchings are equal. If the product $\sigma$ of the transpositions is odd,
compose it with the transposition of the two ends of an edge of $M_2$ that does not meet $W$.
Such an edge exists because $|W| \lt n/2$, and the transposition maps $M_2$ to itself.

## Symmetric functions on matchings are juntas

```{prf:definition} Juntas
:label: def-matching-symmetric-sdp-junta
:nonumber:

A real function $h$ on the perfect matchings is a *junta of size less than $k$* if there is a
set $W$ of fewer than $k$ vertices such that $h$ depends only on the edges inside $W$:
$h(M_1) = h(M_2)$ for all perfect matchings $M_1$ and $M_2$ with the same edges inside $W$.
```

The group $A_n$ acts on the functions on the perfect matchings by
$(g \cdot h)(M) = h(g^{-1} M)$.

```{prf:proposition} Symmetric functions on matchings are juntas
:label: prop-matching-symmetric-sdp-juntas
:enumerator: 3.3

Let $n \ge 10$ and $4k \le n$, and let $\mathcal{H}$ be a set of fewer than $\binom{n}{k}$
functions on the perfect matchings of the complete graph on $n$ vertices that is invariant
under $A_n$. Then every function of $\mathcal{H}$ is a junta of size less than $k$.
```

The orbit of $h \in \mathcal{H}$ lies in $\mathcal{H}$, so the stabilizer of $h$ has index less
than $\binom{n}{k}$ in $A_n$. By the theorem on subgroups of small index it contains all even
permutations that fix a set $W$ of fewer than $k$ vertices pointwise. By the lemma, two perfect
matchings with the same edges inside $W$ are mapped to each other by such a permutation, and
$h$ takes the same value on them.

## Sums of squares of juntas

```{prf:theorem} Sums of squares of juntas
:label: thm-matching-symmetric-sdp-sum-of-squares
:nonumber:

Let $n \ge 10$ and $4k \le n$, and let the perfect matching problem on $n$ vertices with the
guarantee $\max f + \varepsilon/2$ have an $A_n$-symmetric SDP formulation of size $d$ with
$\binom{d+1}{2} \lt \binom{n}{k}$. Then for every set $U$ of odd size there are functions
$q_1, \dots, q_{d^2}$ on the perfect matchings, each a linear combination of juntas of size less
than $k$, and a constant $c \ge 0$ with

$$
\frac{|U| - 1 + \varepsilon}{2} - |E[U] \cap M| = \sum_j q_j(M)^2 + c
  \qquad \text{for all perfect matchings } M .
$$
```

This is the first part of the proof of the main theorem (Theorem 3.10 of the paper). The sum
of squares lemma of the core gives an invariant set of at most $\binom{d+1}{2}$ functions, the
entries of the square roots of the matrices of the perfect matchings, and by the proposition
they are juntas. A junta of size less than $k$ is a polynomial of degree less than $k/2$ in the
indicator variables of the edges, because a matching has fewer than $k/2$ edges inside a set of
fewer than $k$ vertices. So the theorem gives a sum of squares certificate of degree less than
$k$ for the inequality $|E[U] \cap M| \le (|U| - 1 + \varepsilon)/2$ over the perfect
matchings. The paper concludes by showing that for a set $U$ of about $n/2$ vertices such a
certificate needs degree $\Omega(n)$.

## The matching polynomials

A sum of squares certificate over the perfect matchings is an identity between functions. To
compare it with a lower bound on the degree of proofs, the paper turns it into an identity
between polynomials, with an explicit multiple of the constraints that define the perfect
matchings. The polynomials have one variable $x_{uv} = x_{vu}$ for every edge $\{u, v\}$ of the
complete graph.

```{prf:definition} The variables
:label: def-matching-symmetric-sdp-edge-var
:nonumber:

For vertices $u \ne v$, $x_{uv}$ is the variable of the edge $\{u, v\}$ in the polynomial ring
over $\mathbb{R}$ with one variable for every edge. For $u = v$ we set $x_{uu} = 0$.
```

```{prf:definition} The point of a matching
:label: def-matching-symmetric-sdp-edge-indicator
:nonumber:

The point of a matching $M$ has the coordinate $1$ at the edges of $M$ and $0$ at the other
edges. The value of a polynomial at $M$ is its value at this point.
```

All cliques live in the same polynomial ring. This is convenient for the induction below, which
removes vertices. The perfect matchings of a clique, as maps on all vertices, are those of the
entry [Extended formulations: the core](../extended-formulations-core/index.md#def-extended-formulations-core-perfect-matching-on).

```{prf:definition} Perfect matchings of a clique
:label: def-matching-symmetric-sdp-perfect-matching-on
:nonumber:

A perfect matching of the complete graph on a set $S$ of vertices is, as a map on all vertices,
an involution that maps $S$ to itself without fixed points and fixes the vertices outside $S$.
```

```{prf:definition} The edges inside a set
:label: def-matching-symmetric-sdp-edges-in
:nonumber:

$E[S]$ is the set of the edges with both ends in $S$. A polynomial *in the variables of $S$* is
a polynomial in the variables $x_e$, $e \in E[S]$.
```

```{prf:definition} The matching constraints of degree two
:label: def-matching-symmetric-sdp-quad-constraints
:nonumber:

For a set $S$ of vertices these are the polynomials $x_{uv} x_{uw}$ for $u, v, w \in S$ with
$v \ne w$, and $x_{uv}^2 - x_{uv}$ for $u, v \in S$.
```

```{prf:definition} The matching constraints of degree one
:label: def-matching-symmetric-sdp-lin-constraints
:nonumber:

For a set $S$ of vertices these are the polynomials $\sum_{u \in S} x_{uv} - 1$ for $v \in S$.
```

Together these are the polynomials $\mathcal{P}_n$ of the paper, for the clique $S$: no vertex
is matched twice, every vertex is matched, and the variables take the values $0$ and $1$.

```{prf:definition} Derivations of bounded degree
:label: def-matching-symmetric-sdp-derivations
:nonumber:

A polynomial $F$ has a *derivation of degree at most $d$* from the matching constraints of $S$
if $F = \sum_i q_i p_i$ for polynomials $q_i$ and matching constraints $p_i$ of $S$ such that
$\deg q_i + 2 \le d$ if $p_i$ has degree two and $\deg q_i + 1 \le d$ if $p_i$ has degree one.
These polynomials form a subspace $D_d(S)$. In the notation of the paper,
$F \simeq_{(\mathcal{P}, d)} G$ means $F - G \in D_d(S)$.
```

```{prf:proposition} The degree of a term
:label: prop-matching-symmetric-sdp-derivations-literal
:nonumber:

For a clique $S$ with at least two vertices, $D_d(S)$ is the set of the combinations
$\sum_i q_i p_i$ of matching constraints $p_i$ of $S$ with $\deg(q_i p_i) \le d$ for all $i$.
```

This is the definition of the paper. The polynomial ring has no zero divisors, and for a clique
with at least two vertices a constraint that is not zero has exactly the degree of its type.

```{prf:proposition} Derivations vanish at the perfect matchings
:label: prop-matching-symmetric-sdp-derivations-vanish
:nonumber:

A polynomial in $D_d(S)$ is zero at every perfect matching of the clique $S$.
```

```{prf:definition} The action on polynomials
:label: def-matching-symmetric-sdp-perm-poly
:nonumber:

A permutation $\sigma$ of the vertices acts on the polynomials by
$\sigma \cdot x_{uv} = x_{\sigma(u) \sigma(v)}$.
```

```{prf:proposition} Rules for derivations
:label: prop-matching-symmetric-sdp-derivation-rules
:nonumber:

Let $F \in D_d(S)$. Then $F \in D_e(S)$ for all $e \ge d$; $q F \in D_{e + d}(S)$ for every
polynomial $q$ of degree at most $e$; and $\sigma \cdot F \in D_d(S)$ for every permutation
$\sigma$ of the vertices that maps $S$ into itself.
```

```{prf:lemma} A new edge
:label: lem-matching-symmetric-sdp-degree-increase
:enumerator: 3.8

Let $F \in D_d(S)$, and let $a \ne b$ be two vertices outside $S$. Then
$F x_{ab} \in D_{d+1}(S \cup \{a, b\})$.
```

The constraints of degree two of $S$ are constraints of the larger clique. For the degree
constraint of a vertex $v \in S$,

$$
\Bigl( \sum_{u \in S} x_{uv} - 1 \Bigr) x_{ab}
  = \Bigl( \sum_{u \in S \cup \{a, b\}} x_{uv} - 1 \Bigr) x_{ab}
    - x_{av} x_{ab} - x_{bv} x_{ab} ,
$$

and the last two terms are constraints of degree two.

```{prf:definition} Symmetrization
:label: def-matching-symmetric-sdp-symm
:nonumber:

The symmetrization of a polynomial $F$ over the clique $S$ is the sum
$\sum_\sigma \sigma \cdot F$ over the permutations $\sigma$ of $S$, extended by the identity
outside $S$.
```

```{prf:lemma} Symmetrized polynomials are constant
:label: lem-matching-symmetric-sdp-symmetrization
:enumerator: 3.7

Let $G$ be a polynomial of degree at most $d$ in the variables of $S$. Then there is a constant
$c$ with $\sum_\sigma \sigma \cdot G - c \in D_d(S)$.
```

It suffices to treat a product $m$ of variables, by induction on its degree. If a variable
occurs twice in $m$, one copy can be removed with $x_e^2 - x_e$. If two different edges of $m$
have a common end, $m$ is a multiple of a constraint $x_{uv} x_{uw}$. Otherwise write
$m = m' x_{uv}$, and let $R$ be the set of the vertices of $S$ other than $u$ that are not on an
edge of $m'$. The transposition of $v$ with $w \in R$ maps $m$ to $m' x_{uw}$, and

$$
\sum_{w \in R} m' x_{uw} - m' = m' \Bigl( \sum_{w \in S} x_{uw} - 1 \Bigr)
  - \sum_{w \in S \setminus R} m' x_{uw} \in D_{\deg m}(S) ,
$$

since for $w$ on an edge of $m'$ the product $m' x_{uw}$ is a multiple of a constraint of degree
two. The symmetrization does not change when its argument is moved by a transposition, so $|R|$
times the symmetrization of $m$ is congruent to the symmetrization of $m'$. The paper proves the
lemma through three lemmas on partial matchings (Lemmas 3.4 to 3.6) and the count of the
stabilizer of a partial matching; these are not needed here.

## Low-degree derivations

```{prf:theorem} Low-degree derivations, for a clique
:label: thm-matching-symmetric-sdp-derivation-clique
:nonumber:

Let $S$ be a set with an even number of vertices, and let $F$ be a polynomial in the variables
of $S$ that is zero at all perfect matchings of the clique $S$. Then
$F \in D_{2 \deg F - 1}(S)$.
```

```{prf:theorem} Low-degree derivations
:label: thm-matching-symmetric-sdp-derivation
:enumerator: 3.9

Let $n$ be even. Every polynomial $F$ that is zero at all perfect matchings of the complete
graph on $n$ vertices has a derivation of degree $2 \deg F - 1$ from the matching constraints.
```

In particular the ideal generated by the matching constraints is the ideal of all polynomials
that vanish on the perfect matchings, and its elements of degree $d$ are generated in degree
$2d - 1$. The proof is by induction on $d = \deg F$, for all cliques at once. For $d = 0$ the
polynomial is a constant, and it is zero because a perfect matching exists.

*The transposition claim.* Let $\tau$ be the transposition of two vertices $a$ and $u$ of $S$.
Then $F - \tau \cdot F \in D_{2d-1}(S)$. In this difference the monomials without an edge at
$a$ or at $u$ cancel. For $d = 1$ it is therefore a combination
$\sum_w \delta_w (x_{aw} - x_{uw})$ over the other vertices $w$ of $S$. Evaluating at a perfect
matching that contains $\{a, w_1\}$ and $\{u, w_2\}$ gives $\delta_{w_1} = \delta_{w_2}$, so the
difference is a multiple of the difference of the degree constraints at $a$ and at $u$. For
$d \ge 2$, a monomial $m' x_{ab}$ with $b \ne u$ is congruent in degree $d + 1$ to
$\sum_w m' x_{ab} x_{uw}$ over the vertices $w \notin \{a, b, u\}$, by the degree constraint at
$u$; and $m' x_{ab} x_{uw}$ is congruent to $m'' x_{ab} x_{uw}$, where $m''$ is $m'$ contracted
along the two edges: the variables of $\{a, b\}$ and $\{u, w\}$ are set to $1$ and the variables
of the other edges at these four vertices to $0$. Monomials with an edge at $u$ are treated in
the same way, and those with the edge $\{a, u\}$ are contracted along it. So

$$
F - \tau \cdot F \;\equiv\; \sum_{b \ne w} R_{bw}\, x_{ab} x_{uw} + R_0\, x_{au}
  \pmod{D_{d+1}(S)}
$$

with polynomials $R_{bw}$ of degree at most $d - 1$ in the variables of
$S \setminus \{a, b, u, w\}$ and $R_0$ of degree at most $d - 1$ in the variables of
$S \setminus \{a, u\}$. A perfect matching $N$ of the clique on $S \setminus \{a, b, u, w\}$
extends to a perfect matching of $S$ with the edges $\{a, b\}$ and $\{u, w\}$, at which the
left-hand side vanishes and the right-hand side is $R_{bw}(N)$. So $R_{bw}$ vanishes on the
perfect matchings of the smaller clique, and by induction $R_{bw} \in D_{2d-3}$ there. By the
lemma on a new edge, applied twice, $R_{bw} x_{ab} x_{uw} \in D_{2d-1}(S)$, and in the same way
$R_0 x_{au} \in D_{2d-2}(S)$.

*Conclusion.* The image $\tau \cdot F$ again has degree at most $d$ and vanishes on the perfect
matchings, so the claim gives $F - \sigma \cdot F \in D_{2d-1}(S)$ for every permutation
$\sigma$ of $S$, a product of transpositions. Summing over $\sigma$ and using the lemma on
symmetrized polynomials, $|S|!\, F$ is congruent to a constant, which is zero because $F$
vanishes at a perfect matching.

## The main theorem

The certificate of the theorem on sums of squares of juntas is an identity between functions on
the perfect matchings. The first step makes it an identity between polynomials.

```{prf:proposition} Juntas are polynomials of low degree
:label: prop-matching-symmetric-sdp-junta-polynomial
:nonumber:

A junta of size less than $k$ on the perfect matchings of the complete graph is the restriction
of a polynomial of degree at most $k - 1$ in the edge variables.
```

Let the junta $h$ depend only on the edges inside $W$, and let $M$ be a perfect matching with
partner map $\mu$. The product over $w \in W$ of $x_{w \mu(w)}$, if $\mu(w) \in W$, and of
$\sum_{v \notin W} x_{wv}$ otherwise, has degree $|W|$, and its value at a perfect matching is
$1$ if it has the same edges inside $W$ as $M$ and $0$ otherwise. A combination of these
products with the values of $h$ represents $h$. The paper uses the sharper bound $k/2$, which
holds because a matching has at most $|W|/2$ edges inside $W$; the bound $k - 1$ changes the
constants below but not the form of the result.

So in the certificate for an odd set $U$, the functions $q_j$ are polynomials $Q_j$ of degree at
most $k - 1$, and the polynomial

$$
\frac{|U| - 1 + \varepsilon}{2} - \sum_{e \in E[U]} x_e - \sum_j Q_j^2 - c
$$

of degree at most $2k - 2$ vanishes on the perfect matchings. By the theorem on low-degree
derivations it lies in $D_{4k-5}$ of the complete graph on $n$ vertices.

The second step moves this identity to a graph without perfect matchings. Let $m$ be odd with
$2m \le n$. Split the vertices into two copies $S$ and $T$ of an $m$-element set and $n - 2m$
further vertices, which are matched in pairs once and for all, and let $U = S$. Substitute the
variable of an edge inside $S$ or inside $T$ by the variable of the corresponding edge of the
complete graph $K_m$, the variable of an edge of the fixed pairs by $1$, and all other variables
by $0$. This substitution maps every matching constraint of $K_n$ to a matching constraint of
$K_m$ or to zero, so it maps $D_d(K_n)$ into $D_d(K_m)$. It maps the polynomial above to
$\frac{m - 1 + \varepsilon}{2} - \sum_e x_e - \sum_j \tilde{Q}_j^2 - c$, and the sum of the
degree constraints of $K_m$ shows $\sum_e x_e - \frac{m}{2} \in D_1(K_m)$. What remains is a
refutation.

```{prf:theorem} From a small symmetric SDP to a refutation for odd cliques
:label: thm-matching-symmetric-sdp-refutation
:nonumber:

Let $n \ge 10$ be even, $2 \le k$ with $4k \le n$, and $\varepsilon \lt 1$, and let the perfect
matching problem on $n$ vertices with the guarantee $\max f + \varepsilon/2$ have an
$A_n$-symmetric SDP formulation of size $d$ with $\binom{d+1}{2} \lt \binom{n}{k}$. Then for
every odd $m$ with $2m \le n$ there are polynomials $G_1, \dots, G_N$ in the edge variables of
$K_m$ and a constant $c' \gt 0$ with

$$
c' + \sum_i G_i^2 \in D_{4k-5}(K_m) .
$$
```

Here $c' = \frac{1 - \varepsilon}{2} + c$. The left-hand side is positive at every real point,
and the right-hand side vanishes at every perfect matching of $K_m$; there is no contradiction,
because $K_m$ has no perfect matching. The identity is a proof of this fact in the sum of
squares proof system, a *refutation* of the matching constraints of $K_m$, of degree $4k - 5$.
This statement needs no hypothesis.

```{prf:definition} A degree bound for refutations on odd cliques
:label: def-matching-symmetric-sdp-odd-clique-bound
:nonumber:

A function $\ell$ on the natural numbers is a *degree bound for odd cliques* if for every odd
$m$, every constant $c \gt 0$ and all polynomials $G_1, \dots, G_N$ in the edge variables of
$K_m$: if $c + \sum_i G_i^2 \in D_D(K_m)$, then $D \ge \ell(m)$.
```

@grigoriev2001linear [Corollary 2] proved that every refutation of the principle
$\mathrm{MOD}_2^m$ in the Positivstellensatz calculus has degree $\Omega(m)$. For odd $m$ this
principle says that $m$ points cannot be partitioned into pairs, its equations are the matching
constraints of $K_m$, and an identity as above is a refutation in this calculus. So there is a
degree bound for odd cliques that grows linearly in $m$. This is Theorem 3.11 of the paper; it
is not formalized here.

```{prf:theorem} The matching problem has no small symmetric SDP
:label: thm-matching-symmetric-sdp-main
:enumerator: 3.10

Let $\ell$ be a degree bound for odd cliques. Let $n \ge 10$ be even, $m$ odd with $2m \le n$,
and $2 \le k$ with $4k \le n$ and $4k - 5 \lt \ell(m)$, and let $\varepsilon \lt 1$. Then every
$A_n$-symmetric SDP formulation of the perfect matching problem on $n$ vertices with the
guarantee $\max f + \varepsilon/2$ has a size $d$ with

$$
\binom{n}{k} \le \binom{d+1}{2} .
$$
```

```{prf:corollary} Exponential size
:label: cor-matching-symmetric-sdp-exponential
:nonumber:

Let $t \ge 1$ be such that $m \mapsto \lfloor m/t \rfloor$ is a degree bound for odd cliques.
Then for every even $n \ge \max(10, 8t + 2)$ and every $\varepsilon \lt 1$, every
$A_n$-symmetric SDP formulation of the perfect matching problem on $n$ vertices with the
guarantee $\max f + \varepsilon/2$ has a size $d$ with

$$
2^{\lfloor n/(8t) \rfloor} \le (d + 1)^2 .
$$
```

Take $m$ to be $n/2$ or $n/2 - 1$, whichever is odd, and
$k = \lfloor \lfloor m/t \rfloor / 4 \rfloor + 1$; then $\binom{n}{k} \ge 2^k$ and
$\binom{d+1}{2} \le (d+1)^2$. With the theorem of Grigoriev this is the main theorem of the
paper: the size is at least $2^{\alpha n}$ for a constant $\alpha \gt 0$.

## The traveling salesperson problem

The second result of the paper is about the asymmetric metric traveling salesperson problem:
among the symmetric SDPs for this problem, those of the sum of squares hierarchy are optimal up
to the level. A tour of $n$ vertices is a bijection $\sigma$ from the vertices to the positions
$0, \dots, n - 1$. The vertex $u$ is at the position $\sigma(u)$, and the tour returns from the
last position to the first.

```{prf:definition} The next position
:label: def-matching-symmetric-sdp-next-pos
:nonumber:

For a position $i$ among $n$ positions, the next position $i^+$ is $i + 1$ if $i \lt n - 1$,
and $0$ if $i = n - 1$.
```

```{prf:definition} Metric instances
:label: def-matching-symmetric-sdp-metric
:nonumber:

A *metric instance* on a set $V$ of vertices is a function $d \colon V \times V \to \mathbb{R}$
with $d(u, v) \ge 0$, $d(u, u) = 0$ and $d(u, w) \le d(u, v) + d(v, w)$ for all vertices. It
need not be symmetric.
```

```{prf:definition} The value of a tour
:label: def-matching-symmetric-sdp-tour-value
:nonumber:

The value of the tour $\sigma$ for the distances $d$ is
$\operatorname{val}_d(\sigma) = \sum_{i} d\bigl(\sigma^{-1}(i), \sigma^{-1}(i^+)\bigr)$, the sum
over the $n$ positions.
```

```{prf:definition} The optimum
:label: def-matching-symmetric-sdp-tour-opt
:nonumber:

The optimum $\min \operatorname{val}_d$ of the distances $d$ is the infimum of the values of
the tours of the vertices through $n$ positions.
```

```{prf:proposition} The optimum is attained
:label: prop-matching-symmetric-sdp-tour-opt-spec
:nonumber:

$\min \operatorname{val}_d \le \operatorname{val}_d(\sigma)$ for every tour $\sigma$, and if
there is a tour, then $\min \operatorname{val}_d$ is the value of a tour.
```

The symmetries of the problem are the permutations of the vertices.

```{prf:definition} The action on tours
:label: def-matching-symmetric-sdp-tour-action
:nonumber:

A permutation $g$ of the vertices acts on the tours by $(g \cdot \sigma)(v) = \sigma(g^{-1}(v))$:
in $g \cdot \sigma$ the vertex $g(v)$ has the position that $v$ has in $\sigma$.
```

```{prf:definition} The action on metric instances
:label: def-matching-symmetric-sdp-metric-action
:nonumber:

A permutation $g$ of the vertices acts on the metric instances by
$(g \cdot d)(u, v) = d(g^{-1}(u), g^{-1}(v))$.
```

```{prf:definition} Symmetric SDP formulation of the traveling salesperson problem
:label: def-matching-symmetric-sdp-symmetric-tour-sdp
:nonumber:

A *symmetric SDP formulation of the traveling salesperson problem on $V$ within the factor
$\rho$* is a
[symmetric SDP formulation](../extended-formulations-core/index.md#def-extended-formulations-core-symmetric-sdp-formulation)
for the alternating group of $V$ of the minimization problem with the tours as feasible
solutions, the metric instances as instances, the value $\operatorname{val}_d(\sigma)$, the
completeness guarantee $\min \operatorname{val}_d / \rho$ and the soundness guarantee
$\min \operatorname{val}_d$.
```

So there is a spectrahedron with a point for every tour and an affine function for every metric
instance, equal to the value at the points of the tours and at least
$\min \operatorname{val}_d / \rho$ on the spectrahedron, and the even permutations of the
vertices act compatibly on all of these. Every instance satisfies the soundness guarantee.

## Symmetric functions on tours are juntas

```{prf:definition} Juntas on tours
:label: def-matching-symmetric-sdp-tour-junta
:nonumber:

A function $h$ on the tours is a *junta of size less than $k$* if there is a set $W$ of fewer
than $k$ vertices such that $h(\sigma_1) = h(\sigma_2)$ for any two tours of the same parity in
which every vertex of $W$ has the same position. Two tours $\sigma_1$, $\sigma_2$ have the same
parity if the permutation $\sigma_2^{-1} \sigma_1$ of the vertices is even.
```

```{prf:proposition} Symmetric functions on tours are juntas
:label: prop-matching-symmetric-sdp-tour-juntas
:enumerator: 4.2

Let $N \ge 10$ and $4k \le N$, and let $\mathcal{H}$ be a set of fewer than $\binom{N}{k}$ real
functions on the tours of $N$ vertices that is invariant under the alternating group: with $h$
it contains $\sigma \mapsto h(\sigma \circ g)$ for every even permutation $g$ of the vertices.
Then every function of $\mathcal{H}$ is a junta of size less than $k$.
```

The stabilizer of $h$ has index less than $\binom{N}{k}$, so by the
[theorem on subgroups of small index](../small-index-subgroups/index.md) it contains all even
permutations that fix a set $W$ of fewer than $k$ vertices pointwise. If two tours have the same
parity and the vertices of $W$ have the same positions in both, then
$g = \sigma_2^{-1} \sigma_1$ is such a permutation, and $\sigma_1 = \sigma_2 \circ g$. This is
simpler than for matchings, where the lemma on even permutations is needed.

## Tours of the doubled instance

A junta may depend on the parity of the tour. The paper removes this dependence by doubling the
vertices: all tours that come from tours of the original instance then have the same parity.

```{prf:definition} The doubled instance
:label: def-matching-symmetric-sdp-double-metric
:nonumber:

For distances $d$ on $V$, the doubled instance on $V \times \{0, 1\}$ has the distances
$d'((u, a), (v, b)) = d(u, v)$. The two copies $(v, 0)$ and $(v, 1)$ of a vertex are at distance
zero.
```

```{prf:definition} The doubled tour
:label: def-matching-symmetric-sdp-double-tour
:nonumber:

For a tour $\sigma$ of $V$ through $n$ positions, the doubled tour $\Phi(\sigma)$ of
$V \times \{0, 1\}$ through $2n$ positions has $(v, b)$ at the position $2 \sigma(v) + b$: it
visits the two copies of every vertex one after the other.
```

```{prf:lemma} Tours of the doubled instance
:label: lem-matching-symmetric-sdp-even-tours
:enumerator: 4.3

Let $d$ be a metric instance on $V$. Then the doubled instance is metric, the map $\Phi$ is
injective, and

1. $\operatorname{val}_{d'}(\Phi(\sigma)) = \operatorname{val}_d(\sigma)$ for every tour
   $\sigma$ of $V$;
2. for every tour $\tau$ of $V \times \{0, 1\}$ there is a tour $\sigma$ of $V$ with
   $\operatorname{val}_{d'}(\Phi(\sigma)) \le \operatorname{val}_{d'}(\tau)$;
3. for all tours $\sigma_1$, $\sigma_2$ of $V$, the permutation
   $\Phi(\sigma_2)^{-1} \Phi(\sigma_1)$ of $V \times \{0, 1\}$ is even.
```

The first item holds because the steps between the two copies of a vertex have length zero. For
the third, $\Phi(\sigma_2)^{-1} \Phi(\sigma_1)$ acts as $\sigma_2^{-1} \sigma_1$ on each of the
two copies of $V$, so its sign is a square. For the second, let $b_0$ be the second component of
the vertex at the first position of $\tau$, and keep from the list of the vertices of $\tau$,
in the order of their positions, those with the second component $b_0$. The first components of
the kept vertices list every vertex of $V$ once; this is a tour $\sigma$ of $V$. The closed walk
of $\tau$ passes through the kept vertices in the same order, both start at the same vertex,
and by the triangle inequality omitting vertices from a walk does not make it longer.

```{prf:proposition} The doubled instance has the same optimum
:label: prop-matching-symmetric-sdp-tour-opt-double
:nonumber:

$\min \operatorname{val}_{d'} = \min \operatorname{val}_d$ for every metric instance $d$.
```

## Tours and the tour polynomials

Functions on tours are represented by polynomials in variables $x_{ui}$, one for every vertex
$u$ and every position $i$, where $x_{ui}$ stands for $\sigma(u) = i$. As for matchings, the key
step is a theorem on low-degree derivations (Theorem 4.4). This section proves it, together
with the statements of Section 4.1 of the paper that it rests on.

Vertices and positions are two types $U$ and $P$. The induction removes vertices and positions,
so all statements are for a finite set $S$ of vertices and a finite set $T$ of positions.

```{prf:definition} Cells
:label: def-matching-symmetric-sdp-cells
:nonumber:

A *cell* is a pair $(u, i)$ of a vertex and a position. The cells of $S$ and $T$ are those with
$u \in S$ and $i \in T$. A polynomial *in the variables of $S$ and $T$* is a polynomial in the
variables $x_{ui}$ of these cells.
```

```{prf:definition} The point of a map
:label: def-matching-symmetric-sdp-tour-point
:nonumber:

The point of a map $\pi$ from the vertices to the positions has the coordinate $1$ at the cells
$(u, \pi(u))$ and $0$ at the other cells. A *tour of $S$ through $T$* is a map that restricts to
a bijection from $S$ to $T$.
```

```{prf:definition} The tour constraints of degree two
:label: def-matching-symmetric-sdp-tour-quad
:nonumber:

For $S$ and $T$ these are the polynomials $x_{ui} x_{uj}$ for $u \in S$ and $i \ne j$ in $T$,
the polynomials $x_{ui} x_{vi}$ for $u \ne v$ in $S$ and $i \in T$, and $x_{ui}^2 - x_{ui}$ for
$u \in S$ and $i \in T$.
```

```{prf:definition} The tour constraints of degree one
:label: def-matching-symmetric-sdp-tour-lin
:nonumber:

For $S$ and $T$ these are the polynomials $\sum_{i \in T} x_{ui} - 1$ for $u \in S$ and
$\sum_{u \in S} x_{ui} - 1$ for $i \in T$.
```

Together these are the polynomials $\mathcal{Q}_n$ of the paper: no vertex is at two positions,
no position has two vertices, every vertex has a position, every position has a vertex, and the
variables take the values $0$ and $1$.

```{prf:definition} Derivations from the tour constraints
:label: def-matching-symmetric-sdp-tour-derivations
:nonumber:

A polynomial $F$ has a *derivation of degree at most $d$* from the tour constraints of $S$ and
$T$ if $F = \sum_k q_k p_k$ for polynomials $q_k$ and tour constraints $p_k$ of $S$ and $T$ such
that $\deg q_k + 2 \le d$ if $p_k$ has degree two and $\deg q_k + 1 \le d$ if $p_k$ has degree
one. These polynomials form a subspace $D_d(S, T)$.
```

```{prf:proposition} The degree of a term, for tours
:label: prop-matching-symmetric-sdp-tour-derivations-literal
:nonumber:

If $|S| = |T|$, then $D_d(S, T)$ is the set of the combinations $\sum_k q_k p_k$ of tour
constraints $p_k$ of $S$ and $T$ with $\deg(q_k p_k) \le d$ for all $k$.
```

This is the count of the paper. If $S$ is not empty and $T$ is empty, the constraint of a vertex
is the constant $-1$, and the two counts differ.

```{prf:proposition} Derivations vanish at the tours
:label: prop-matching-symmetric-sdp-tour-derivations-vanish
:nonumber:

A polynomial in $D_d(S, T)$ is zero at the point of every tour of $S$ through $T$.
```

```{prf:definition} The action of the permutations of the vertices
:label: def-matching-symmetric-sdp-vertex-perm
:nonumber:

A permutation $\sigma$ of the vertices acts on the polynomials by
$\sigma \cdot x_{ui} = x_{\sigma(u)\, i}$. The positions are not moved.
```

```{prf:proposition} Rules for derivations from the tour constraints
:label: prop-matching-symmetric-sdp-tour-derivation-rules
:nonumber:

Let $F \in D_d(S, T)$. Then $F \in D_e(S, T)$ for all $e \ge d$; $q F \in D_{e + d}(S, T)$ for
every polynomial $q$ of degree at most $e$; and $\sigma \cdot F \in D_d(S, T)$ for every
permutation $\sigma$ of the vertices that maps $S$ into itself.
```

```{prf:lemma} A new cell
:label: lem-matching-symmetric-sdp-tour-degree-increase
:enumerator: 4.9

Let $F \in D_d(S, T)$, let $a$ be a vertex outside $S$ and $b$ a position outside $T$. Then
$F x_{ab} \in D_{d+1}(S \cup \{a\}, T \cup \{b\})$.
```

The constraints of degree two of $S$ and $T$ are constraints of the larger sets. For the
constraint of a vertex $u \in S$ and of a position $i \in T$,

$$
\begin{aligned}
\Bigl( \sum_{j \in T} x_{uj} - 1 \Bigr) x_{ab}
  &= \Bigl( \sum_{j \in T \cup \{b\}} x_{uj} - 1 \Bigr) x_{ab} - x_{ub} x_{ab} , \\
\Bigl( \sum_{v \in S} x_{vi} - 1 \Bigr) x_{ab}
  &= \Bigl( \sum_{v \in S \cup \{a\}} x_{vi} - 1 \Bigr) x_{ab} - x_{ai} x_{ab} ,
\end{aligned}
$$

and the last terms are constraints of degree two: two vertices at the position $b$, and the
vertex $a$ at two positions. The paper states the lemma for two new vertices $a$, $b$ and two
new positions with the same names and the product $x_{ab} x_{ba}$; the proof of the theorem
needs the cells $(a, b)$ and $(u, v)$ of two vertices and two positions that are not related,
see the errata.

```{prf:definition} Symmetrization over the vertices
:label: def-matching-symmetric-sdp-tour-symm
:nonumber:

The symmetrization of a polynomial $F$ over $S$ is the sum $\sum_\sigma \sigma \cdot F$ over the
permutations $\sigma$ of $S$, extended by the identity outside $S$.
```

```{prf:corollary} Symmetrized tour polynomials are constant
:label: cor-matching-symmetric-sdp-tour-symmetrization
:enumerator: 4.8

Let $G$ be a polynomial of degree at most $d$ in the variables of $S$ and $T$. Then there is a
constant $c$ with $\sum_\sigma \sigma \cdot G - c \in D_d(S, T)$.
```

The proof is the one of the lemma for matchings. Let $m$ be a product of variables. If a
variable occurs twice in $m$, one copy can be removed. If two different cells of $m$ have the
same vertex or the same position, $m$ is a multiple of a constraint of degree two. Otherwise
write $m = m' x_{ui}$, and let $R$ be the set of the vertices of $S$ that are in no cell of
$m'$; it contains $u$. The transposition of $u$ with $w \in R$ maps $m$ to $m' x_{wi}$, and

$$
\sum_{w \in R} m' x_{wi} - m' = m' \Bigl( \sum_{w \in S} x_{wi} - 1 \Bigr)
  - \sum_{w \in S \setminus R} m' x_{wi} \in D_{\deg m}(S, T) ,
$$

since a vertex $w$ of a cell $(w, j)$ of $m'$ has $j \ne i$, so $m' x_{wi}$ is a multiple of
$x_{wj} x_{wi}$. Hence $|R|$ times the symmetrization of $m$ is congruent to the symmetrization
of $m'$. Lemmas 4.5 to 4.7 of the paper are not needed.

```{prf:theorem} Low-degree derivations, for sets of vertices and positions
:label: thm-matching-symmetric-sdp-tour-derivation-sets
:nonumber:

Let $S$ be a set of vertices and $T$ a set of positions with $|S| = |T|$, and let $F$ be a
polynomial in the variables of $S$ and $T$ that is zero at all tours of $S$ through $T$. Then
$F \in D_{2 \deg F - 1}(S, T)$.
```

Here the type of the positions is assumed to be nonempty, so that maps from the vertices to the
positions exist.

```{prf:theorem} Low-degree derivations for tours
:label: thm-matching-symmetric-sdp-tour-derivation
:enumerator: 4.4

Let there be $n$ vertices and $n$ positions. Every polynomial $F$ in the variables $x_{ui}$ that
is zero at the points of all bijections from the vertices to the positions has a derivation of
degree $2 \deg F - 1$ from the tour constraints.
```

The proof follows the one for matchings, by induction on $d = \deg F$ for all $S$ and $T$ of the
same size. Let $\tau$ be the transposition of two vertices $a$ and $u$ of $S$. In
$F - \tau \cdot F$ the monomials without a cell of $a$ or of $u$ cancel. For $d = 1$ the
difference is $\sum_{j \in T} \delta_j (x_{aj} - x_{uj})$; evaluating at a tour with $a$ at the
position $b$ and $u$ at the position $v$ gives $\delta_b = \delta_v$, so the difference is a
multiple of the difference of the constraints of the vertices $a$ and $u$. For $d \ge 2$, a
monomial $m' x_{ab}$ is congruent in degree $d + 1$ to $\sum_{v \ne b} m' x_{ab} x_{uv}$, by the
constraint of the vertex $u$ and since $x_{ab} x_{ub}$ is a constraint; and $m'$ can be
contracted along the cells $(a, b)$ and $(u, v)$: the variables of these two cells are set to
$1$ and the variables of the other cells with the vertex $a$ or $u$ or the position $b$ or $v$
to $0$. So

$$
F - \tau \cdot F \;\equiv\; \sum_{b \ne v} R_{bv}\, x_{ab} x_{uv} \pmod{D_{d+1}(S, T)}
$$

with polynomials $R_{bv}$ of degree at most $d - 1$ in the variables of $S \setminus \{a, u\}$
and $T \setminus \{b, v\}$. A tour of $S \setminus \{a, u\}$ through $T \setminus \{b, v\}$
extends to a tour of $S$ through $T$ with $a$ at $b$ and $u$ at $v$, at which the left-hand
side vanishes and the right-hand side is the value of $R_{bv}$. By induction
$R_{bv} \in D_{2d-3}(S \setminus \{a, u\}, T \setminus \{b, v\})$, and by the lemma on a new
cell, applied twice, $R_{bv} x_{ab} x_{uv} \in D_{2d-1}(S, T)$. So
$F - \sigma \cdot F \in D_{2d-1}(S, T)$ for all permutations $\sigma$ of $S$, and with the
corollary on symmetrized polynomials $|S|!\, F$ is congruent to a constant, which is zero
because a tour exists.

## Sum of squares relaxations are optimal among symmetric SDPs

```{prf:definition} The polynomial of the value
:label: def-matching-symmetric-sdp-tour-poly
:nonumber:

For distances $d$ on $n$ vertices,
$\operatorname{val}_d(x) = \sum_i \sum_{u, v} d(u, v)\, x_{ui}\, x_{v i^+}$, the sum over the
positions $i$ and the vertices $u$, $v$.
```

```{prf:proposition} The polynomial of the value at a tour
:label: prop-matching-symmetric-sdp-tour-poly-value
:nonumber:

At the point of a tour $\sigma$, the polynomial $\operatorname{val}_d(x)$ takes the value
$\operatorname{val}_d(\sigma)$.
```

```{prf:definition} Bounds from the sum of squares relaxation
:label: def-matching-symmetric-sdp-lasserre-bound
:nonumber:

The sum of squares relaxation of level $D$ *proves the lower bound $c$* for the distances $d$ on
$n$ vertices if there are polynomials $G_1, \dots, G_N$ with $2 \deg G_i \le D$ and

$$
\operatorname{val}_d(x) - c - \sum_i G_i^2 \in D_D
$$

for the tour constraints of all vertices and all positions.
```

This says that $c$ is feasible for the dual of the Lasserre relaxation of level $D$ of the
paper: $\operatorname{val}_d - c \simeq_{(\mathcal{Q}_n, D)} \sum_p p^2$. The relaxation
approximates the problem within the factor $\rho$ if it proves the bound
$\min \operatorname{val}_d / \rho$ for every metric instance.

```{prf:proposition} Bounds from the relaxation are valid
:label: prop-matching-symmetric-sdp-lasserre-sound
:nonumber:

If the sum of squares relaxation of some level proves the lower bound $c$ for the distances
$d$, then $c \le \operatorname{val}_d(\sigma)$ for every tour $\sigma$.
```

```{prf:proposition} Functions of the positions of few vertices
:label: prop-matching-symmetric-sdp-positions-polynomial
:nonumber:

Let $W$ be a set of vertices and $g$ a function on the tours with $g(\sigma_1) = g(\sigma_2)$
whenever every vertex of $W$ has the same position in $\sigma_1$ and in $\sigma_2$. Then there
is a polynomial $Q$ of degree at most $|W|$ in the variables $x_{ui}$ with
$Q(\sigma) = g(\sigma)$ for all tours $\sigma$.
```

The product $\prod_{w \in W} x_{w\, \sigma_0(w)}$ is the indicator of the tours in which the
vertices of $W$ have the same positions as in $\sigma_0$, and $g$ is a combination of these
indicators.

```{prf:theorem} Sum of squares relaxations are optimal among symmetric SDPs
:label: thm-matching-symmetric-sdp-lasserre-optimal
:enumerator: 4.1

Let $V$ be a set of $n \ge 5$ vertices and $2 \le k$ with $2k \le n$. Suppose that the
traveling salesperson problem on the $2n$ vertices $V \times \{0, 1\}$ has a symmetric SDP
formulation within the factor $\rho$ of size $r$ with $\binom{r+1}{2} \lt \binom{2n}{k}$. Then
for every metric instance $d$ on $V$ the sum of squares relaxation of level $4k - 5$ proves the
lower bound $\min \operatorname{val}_d / \rho$.
```

Let $d'$ be the doubled instance. By the
[sum of squares lemma](../extended-formulations-core/index.md#thm-extended-formulations-core-symmetric-sdp-sum-of-squares)
of the core there are an invariant set $\mathcal{H}'$ of at most $\binom{r+1}{2}$ functions on
the tours of $V \times \{0, 1\}$, functions $h_j$ in its span and a constant $\mu \ge 0$ with

$$
\operatorname{val}_{d'}(\tau) - \min \operatorname{val}_{d'} / \rho = \sum_j h_j(\tau)^2 + \mu
$$

for all tours $\tau$. The functions of $\mathcal{H}'$ are juntas of size less than $k$. For
$\tau = \Phi(\sigma)$ the left-hand side is $\operatorname{val}_d(\sigma) -
\min \operatorname{val}_d / \rho$, by the lemma on the doubled instance. All doubled tours have
the same parity, and the position of $(v, b)$ in $\Phi(\sigma)$ is determined by the position
of $v$ in $\sigma$. So for a junta $h'$ with the set $W'$, the function
$\sigma \mapsto h'(\Phi(\sigma))$ depends only on the positions of the fewer than $k$ first
components of the elements of $W'$, and is a polynomial of degree at most $k - 1$. Let $Q_j$ be
polynomials of degree at most $k - 1$ with $Q_j(\sigma) = h_j(\Phi(\sigma))$. Then

$$
\operatorname{val}_d(x) - \min \operatorname{val}_d / \rho - \sum_j Q_j^2 - \mu
$$

has degree at most $2k - 2$ and vanishes at all tours, so by the theorem on low-degree
derivations it lies in $D_{4k - 5}$.

:::{admonition} Stronger than the paper
:class: tip

- **The problem and the formulations.** The lower bounds are for the perfect matching problem
  with the objective functions of the complete graphs on the sets of odd size only, and for
  symmetric SDP formulations in the general form of the core. A formulation of the problem of
  the paper, in the form of the paper, restricts to one of these, so in this respect the
  statements are stronger ([](#thm-matching-symmetric-sdp-main)). In other respects they are
  weaker: the theorem of Grigoriev is a hypothesis, and the degree of the refutation and the
  range of $k$ are those described below and in the errata.
- **Theorem 4.4.** The theorem holds for all polynomials that vanish on the tours
  ([](#thm-matching-symmetric-sdp-tour-derivation)); the paper states it for multilinear
  polynomials whose monomials are partial matchings.
:::

:::{note}
**Differences from the paper.** The objective functions here are those of the complete graphs
on the sets of odd size, not all functions $f_F$. A symmetric SDP formulation of the problem of
the paper restricts to one of this problem, so the statements are stronger. Formulations are
those of the core: the spectrahedron is an affine slice $\{x \in L : P(x) \succeq 0\}$ of a
general space, of which the paper's $\{X \succeq 0 : \mathcal{A}(X) = b\}$ with the group
permuting rows and columns is a special case. Lemma 3.1 is proved by a sequence of
transpositions instead of the construction of the paper, which defines the permutation
separately on the three kinds of edges. Lemma 3.2 and Proposition 3.3 are stated for
$4k \le n$ in place of $k \lt n/2$; see the errata. In Proposition 3.3 the set $\mathcal{H}$ is
a finite set of functions, and that a function depends only on the edges in $W$ means that it
takes the same value on perfect matchings with the same edges inside $W$.

The degree of a term $q\,p$ of a derivation is counted as $\deg q$ plus the degree two or one
of the type of the constraint $p$, where the paper takes $\deg(q\,p)$. For a clique with at
least two vertices the two agree for all terms that are not zero. With the paper's count, the
lemma on a new edge would fail for a clique with a single vertex, whose degree constraint is the
constant $-1$. The constraints and derivations of all cliques are taken in one polynomial ring,
where the paper identifies the ring of a smaller clique with a subring. Lemma 3.7 is stated for
polynomials in the variables of the clique and is proved without Lemmas 3.4 to 3.6. In the proof
of Theorem 3.9, the case of degree one follows in the paper from Edmonds' description of the
perfect matching polytope; here it is the transposition claim for $d = 1$, which is elementary,
followed by the same symmetrization as for larger degrees. The paper states the transposition
claim for all permutations and proves it for transpositions by the reduction sketched above; the
contraction of a coefficient along an edge is the step "we may assume that $L'_{bv}$ does not
contain variables incident to $a$, $b$, $u$, $v$".

The main theorem of the paper is unconditional, since it quotes the theorem of Grigoriev; here
the degree bound is a hypothesis, and the reduction to it is a theorem of its own. Juntas are
represented by polynomials of degree at most $k - 1$ in place of $k/2$, so the refutation has
degree $4k - 5$ where the paper has $2k - 1$, and the constant in the exponent is smaller. The
paper takes $m$ to be $n/2$ or $n/2 - 1$; here $m$ is any odd number with $2m \le n$. The paper
assumes $0 \le \varepsilon \lt 1$; only $\varepsilon \lt 1$ is used. The translation of the
additive guarantee $\max f + \varepsilon/2$ into the approximation factor
$1 - \varepsilon/(n-1)$ at the end of the paper's proof is not formalized.

For tours, the vertices and the positions are two types, where the paper uses $[n]$ for both,
and the constraints and derivations are those of a set of vertices and a set of positions. The
constraints $x_{ij} x_{ik}$ and $x_{ij} x_{kj}$ of the paper are taken for $j \ne k$ and for
$i \ne k$. Theorem 4.4 is stated in the paper for multilinear polynomials whose monomials are
partial matchings; here it is for all polynomials, and membership in the ideal is the
hypothesis that the polynomial vanishes on the tours. Corollary 4.8 is proved by the argument
with transpositions used for Lemma 3.7, without Lemmas 4.5 to 4.7. Lemma 4.9 is stated for one
new cell. The case of degree one of Theorem 4.4 is again proved directly, without the
description of the perfect matching polytope of the complete bipartite graph.

A tour is a bijection from a set $V$ of vertices to the positions $0, \dots, n - 1$, and the
distances of an instance are defined for all pairs of vertices, with $d(u, u) = 0$; the paper
has distances for the edges only. Since vertices and positions are different sets, the parity of
a single tour is not defined, and Proposition 4.2 and the third item of Lemma 4.3 are stated for
the parity of one tour relative to another. Proposition 4.2 is for $N \ge 10$ vertices and
$4k \le N$, as Proposition 3.3. In Lemma 4.3 the doubled vertex set is $V \times \{0, 1\}$, and
the doubled instance is metric, which the paper does not mention but needs. The paper says that
it is easy to check with the triangle inequality that every tour is at least as long as a
canonical one; the proof here keeps one copy of every vertex and compares the two closed walks.
In Theorem 4.1 the hypotheses $n \ge 5$ and $2 \le k \le n/2$ are those of Proposition 4.2 for
$2n$ vertices, the condition on the size is $\binom{r+1}{2} \lt \binom{2n}{k}$, which follows
from $r \lt \sqrt{\binom{2n}{k}} - 1$, and nothing is assumed about $\rho$. The level of the
relaxation is $4k - 5$; see the errata. The Lasserre relaxation enters through its dual, as in
the paper: a lower bound is proved by a sum of squares identity modulo the tour constraints.
:::

## Coverage

This entry covers Lemma 3.1, Proposition 3.3, Lemmas 3.7 and 3.8, Theorem 3.9 and the main
theorem (Theorem 3.10) with the degree bound of Grigoriev (Theorem 3.11) as a hypothesis.
Definition 2.2 and Lemma 2.3 are in the core, and Lemma 3.2 is the entry on subgroups of small
index. Lemmas 3.4 to 3.6 are not formalized; the proof of Lemma 3.7 here does not use them. Not
covered are the theorem of Grigoriev and the approximation factor $1 - \varepsilon/(n-1)$.
Section 4, on the traveling salesperson problem, is covered: Theorem 4.1 with the level
$4k - 5$, Proposition 4.2, Lemma 4.3, Theorem 4.4, Corollary 4.8 and Lemma 4.9. Lemmas 4.5 to
4.7 are not formalized and not needed.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/MatchingSymmetricSDP/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/matching-symmetric-sdp.md
```
