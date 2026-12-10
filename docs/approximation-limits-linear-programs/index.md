---
title: "Approximation limits of linear programs (beyond hierarchies) [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/approximation-limits-linear-programs.md
```

:::{note}
This entry formalizes results of the paper *Approximation limits of linear programs (beyond
hierarchies)* by Gábor Braun, Samuel Fiorini, Sebastian Pokutta and David Steurer
[@braun2015approximation]: approximate extended formulations and the slack matrix of a pair
(Theorems 1 and 2), the cut polytope with arbitrary weights (Proposition 3), the linear encoding
of the maximum clique problem and its polyhedral inapproximability (Lemma 7 and Theorem 8), and
polyhedral approximations of a spectrahedron (Lemma 9 and Theorem 10). The lower bound on the
nonnegative rank of the shifts of the unique disjointness matrix (Theorems 5 and 6) is taken
from the entry
[Common information and unique disjointness](../common-information-unique-disjointness/index.md),
which replaces the paper's extension of Razborov's lemma (Lemma 4) and gives better bounds.
Numbers refer to the arXiv version.
:::

Many approximation algorithms solve a linear program and round its solution, and the quality of
the result is limited by how well the linear program approximates the problem. Before this paper,
limits of this kind were known for the linear programs produced by hierarchies such as those of
Sherali and Adams or Lovász and Schrijver. The paper proves limits for *all* linear programs of a
given size, in the way @yannakakis1991expressing and Fiorini, Massar, Pokutta, Tiwary and de Wolf
[@fiorini2015exponential] did for exact formulations.

A problem is encoded by a pair of nested sets $P \subseteq Q$. The polytope $P$ is the convex
hull of the feasible solutions, and the polyhedron $Q$ is cut out by the inequalities
$\langle w, x \rangle \le \max_{z \in P} \langle w, z \rangle$ for the admissible objective
functions $w$. A polyhedron $K$ with $P \subseteq K$ is a relaxation: maximizing over $K$ gives
an upper bound on the optimum. If also $K \subseteq \rho\, Q$, the bound is within a factor
$\rho$ of the optimum for every admissible objective function. So the smallest linear program
that approximates the problem within $\rho$ has as many inequalities as the *extension
complexity of the pair* $(P, \rho\, Q)$, and by the factorization theorem for pairs this is the
nonnegative rank of a slack matrix, up to one. Extensions, the extension complexity
$\operatorname{xc}(P, Q)$ of a pair, the ranks $\operatorname{rank}_+$ and
$\operatorname{rank}_{\mathrm{LP}}$ and the factorization theorem are in the entry
[Extended formulations: the core](../extended-formulations-core/index.md).

For the maximum clique problem the pair is the correlation polytope inside a polyhedron
$Q^{\mathrm{all}}$, and the slack matrix of the dilates contains the shifts of the unique
disjointness matrix. The paper bounds their nonnegative rank by an extension of Razborov's
rectangle corruption lemma [@razborov1992distributional] and obtains that no linear program of
polynomial size approximates the maximum clique within $n^{1/2 - \epsilon}$. Braverman and
Moitra [@braverman2013information] improved the factor to $n^{1 - \epsilon}$, and Braun and
Pokutta [@braun2013common] gave the bound $2^{n/(8\rho)}$ through common information. This entry
states all results with that bound.

## Approximate extended formulations

Let $v_j$ be the feasible solutions of a maximization problem, points of $\mathbb{R}^d$, and let
$w_i$ be the admissible objective functions, with $b_i = \max_j \langle w_i, v_j \rangle$. Then
$P = \operatorname{conv}\{v_j\}$ and $Q = \{x : \langle w_i, x \rangle \le b_i \text{ for all }
i\}$. A *$\rho$-approximate extended formulation* is an extension of a polyhedron $K$ with
$P \subseteq K \subseteq \rho\, Q$, and its size is the number of its inequalities.

```{prf:theorem} Approximate extended formulations and the slack matrix
:label: thm-approximation-limits-linear-programs-dilate-slack
:enumerator: 2

Let $v_j$ be points of a finite-dimensional real vector space, $\langle w_i, x \rangle \le b_i$
linear inequalities, $Q$ the set of their solutions and $P$ the convex hull of the points. Let
$\rho > 0$. Then

$$
\rho\, Q = \{x : \langle w_i, x \rangle \le \rho\, b_i \text{ for all } i\}, \qquad
\operatorname{xc}(P, \rho\, Q) = \operatorname{rank}_{\mathrm{LP}} S^{\rho},
$$

where $S^{\rho}_{ij} = b_i - \langle w_i, v_j \rangle + (\rho - 1)\, b_i$, and

$$
\operatorname{rank}_+ S^{\rho} - 1 \le \operatorname{xc}(P, \rho\, Q) \le
  \operatorname{rank}_+ S^{\rho} .
$$
```

The matrix $S^\rho$ is the slack matrix of the pair $(P, Q)$ with $(\rho - 1)\, b_i$ added to
row $i$. The statement combines the description of the dilate with the factorization theorem
for pairs of the core, which is Theorem 1 of the paper: the extension complexity of a pair is
the LP rank of its slack matrix, and the LP rank differs from the nonnegative rank by at most
one. Nothing is assumed about the numbers $b_i$; for the encoding of a problem they are the
maxima of the objective functions. A minimization problem is the case of the inequalities
$\langle -w_i, x \rangle \le -b_i$ and the factor $\rho^{-1}$.

## Arbitrary objective functions

If every objective function is admissible, then $Q = P$. The paper shows with the maximum cut
problem that in this case no approximation factor helps: the dilates of the cut polytope are as
hard as the cut polytope itself.

```{prf:proposition} Dilates of the correlation polytope
:label: prop-approximation-limits-linear-programs-cor-self
:nonumber:

For every $\rho \ge 0$ and $n \ge 0$,

$$
\operatorname{xc}\bigl(\operatorname{COR}(n + 1), \rho \operatorname{COR}(n + 1)\bigr)
  \ge (3/2)^n - 1 .
$$
```

Index the rows and columns of the matrices by $\{0\} \cup [n]$. For $a \subseteq [n]$ let
$T_a = t t^\top$ with $t = (1, -\chi^a)$. For a vertex $c c^\top$ of the correlation polytope,
$\langle T_a, c c^\top \rangle = \langle t, c \rangle^2 \ge 0$, so the inequality
$\langle T_a, z \rangle \ge 0$ holds on the correlation polytope, and since it is homogeneous it
holds on every dilate. A set $K$ between the polytope and its dilate therefore satisfies these
inequalities and contains the vertices $u u^\top$ with $u = (1, \chi^b)$, whose slack is
$(1 - |a \cap b|)^2$. By the slack matrix bound of the core, $\operatorname{xc}(K)$ is at least
the LP rank of the matrix $M$ of unique disjointness of @fiorini2015exponential, whose
nonnegative rank is at least $(3/2)^n$; the matrix and this bound are in the core.

```{prf:proposition} Dilates of the cut polytope
:label: prop-approximation-limits-linear-programs-cut
:enumerator: 3

For every $\rho \ge 0$ and $n \ge 2$,

$$
\operatorname{xc}\bigl(\operatorname{CUT}(n), \rho \operatorname{CUT}(n)\bigr)
  \ge (3/2)^{n - 2} - 1 .
$$
```

The covariance map is a linear bijection between the cut polytope of the complete graph on
$n$ vertices and the correlation polytope of $n - 1$ elements, and a linear map commutes with
dilation. So a set between $\operatorname{CUT}(n)$ and $\rho \operatorname{CUT}(n)$ is mapped
to a set between $\operatorname{COR}(n - 1)$ and $\rho \operatorname{COR}(n - 1)$ whose extension
complexity is not larger.

## The maximum clique problem

The encoding has dimension $n^2$. A set $X \subseteq [n]$ of vertices is encoded by the matrix
$b b^\top$ of its indicator vector $b$, so the feasible solutions are the vertices of the
correlation polytope, whatever the graph is. The graph enters through the objective function.

```{prf:definition} The objective function of a graph
:label: def-approximation-limits-linear-programs-clique-value
:nonumber:

Let $G$ be a graph with vertex set $S \subseteq [n]$. Its objective function is

$$
\langle w^G, x \rangle = \sum_{i \in S} x_{ii} - \sum_{(i, j)} x_{ij},
$$

where the second sum is over the ordered pairs of distinct non-adjacent vertices of $S$.
```

```{prf:definition} Clique number
:label: def-approximation-limits-linear-programs-clique-number
:nonumber:

The clique number $\omega(G)$ of a graph $G$ with vertex set $S$ is the largest number of
elements of a clique of $G$ contained in $S$.
```

```{prf:lemma} The encoding of the maximum clique problem
:label: lem-approximation-limits-linear-programs-clique-encoding
:nonumber:

For a graph $G$ with vertex set $S \subseteq [n]$,

$$
\max_{b \in \{0, 1\}^n} \langle w^G, b b^\top \rangle = \omega(G),
$$

and the maximum is attained at the indicator vector of a clique of $G$.
```

For the set $X$ of the vertices of $S$ with $b_i = 1$, the value is $|X|$ minus twice the number
of non-edges inside $X$. If $X$ is not a clique, removing an end of a non-edge lowers $|X|$ by
one and the number of non-edges by at least one, so the value does not decrease. By induction
the value is at most the size of a clique, and on a clique it is the size.

```{prf:definition} The outer polyhedron
:label: def-approximation-limits-linear-programs-clique-outer
:nonumber:

$Q^{\mathrm{all}}$ is the set of the matrices $x \in \mathbb{R}^{n \times n}$ with
$\langle w^G, x \rangle \le \omega(G)$ for all graphs $G$ with vertex set contained in $[n]$,
and with $x_{ij} \ge 0$ for all $i \ne j$.
```

```{prf:lemma} The outer polyhedron and the relaxation
:label: lem-approximation-limits-linear-programs-clique-outer
:enumerator: 7

$\operatorname{COR}(n) \subseteq Q^{\mathrm{all}} \subseteq Q(n)$, where $Q(n)$ is the
relaxation of the correlation polytope by the inequalities
$\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle \le 1$.
```

The first inclusion is the previous lemma. For the second, the graph without edges on the
vertex set $a$ has clique number at most one, and its objective function is
$\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle$.

```{prf:definition} The unit box
:label: def-approximation-limits-linear-programs-unit-box
:nonumber:

The unit box is $[0, 1]^{n \times n}$, the set of the matrices with all entries between $0$ and
$1$.
```

```{prf:theorem} A small approximate extended formulation
:label: thm-approximation-limits-linear-programs-clique-trivial
:enumerator: 8

For $n \ge 1$,

$$
\operatorname{COR}(n) \subseteq [0, 1]^{n \times n} \subseteq n\, Q^{\mathrm{all}}
\qquad \text{and} \qquad \operatorname{xc}\bigl([0, 1]^{n \times n}\bigr) \le 2 n^2 .
$$
```

On the unit box $\langle w^G, x \rangle \le |S| \le n\, \omega(G)$, because the diagonal entries
are at most one and the other terms are subtracted. So the unit box is an $n$-approximate
extended formulation with $2n^2$ inequalities.

```{prf:theorem} Polyhedral inapproximability of the maximum clique problem
:label: thm-approximation-limits-linear-programs-clique
:enumerator: 8

For $\rho \ge 1$,

$$
\operatorname{xc}\bigl(\operatorname{COR}(n), \rho\, Q^{\mathrm{all}}\bigr)
  \ge 2^{n / (8 \rho)} - 1 .
$$
```

By Lemma 7 a set between $\operatorname{COR}(n)$ and $\rho\, Q^{\mathrm{all}}$ lies between
$\operatorname{COR}(n)$ and $\rho\, Q(n)$, and for this pair the bound is Theorem 4.5 of the
entry on common information; in the paper it is Theorem 6, with the bound of Theorem 5. For
$\rho = n^{1 - \epsilon}$ the bound is $2^{n^\epsilon / 8} - 1$: an $n^{1 - \epsilon}$-approximate
extended formulation of the maximum clique problem in this encoding has exponential size, while
factor $n$ needs only $2n^2$ inequalities. The paper has the factor $n^{1/2 - \epsilon}$ and the
bound $2^{\Omega(n^{2\epsilon})}$.

## Semidefinite programs

Semidefinite programs of small size cannot be approximated by small linear programs. The witness
is a set with a small semidefinite extension between the correlation polytope and its
relaxation. The semidefinite extension complexity $\operatorname{xc}_{\mathrm{SDP}}$ is defined
in the core.

```{prf:lemma} A spectrahedron between the correlation polytope and its relaxation
:label: lem-approximation-limits-linear-programs-spectrahedron
:enumerator: 9

There is a set $S$ with $\operatorname{COR}(n) \subseteq S \subseteq Q(n)$ and
$\operatorname{xc}_{\mathrm{SDP}}(S) \le n + 1$.
```

The slack matrix $(1 - |a \cap b|)^2$ of the pair has the PSD factorization by the matrices
$T_a$ and $u u^\top$ from above, of size $n + 1$. The entry on exponential lower bounds proves
with it that the semidefinite extension complexity of the pair is at most $n + 1$, and the least
value is attained by some set. In the paper $S$ is the projection of the solutions of
$\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle + \langle T_a, Y \rangle = 1$ with $Y$
positive semidefinite.

```{prf:definition} Neighbourhoods
:label: def-approximation-limits-linear-programs-neighbourhood
:nonumber:

For a set $S$ of matrices and $\varepsilon \ge 0$, the closed $\varepsilon$-neighbourhood of
$S$ in the $\ell_1$-norm is

$$
S^{\varepsilon} = \Bigl\{x : \sum_{i, j} |x_{ij} - y_{ij}| \le \varepsilon
  \text{ for some } y \in S\Bigr\} .
$$
```

```{prf:theorem} Polyhedral inapproximability of semidefinite programs
:label: thm-approximation-limits-linear-programs-sdp
:enumerator: 10

There is a set $S \subseteq \mathbb{R}^{n \times n}$ with
$\operatorname{COR}(n) \subseteq S \subseteq Q(n)$ and
$\operatorname{xc}_{\mathrm{SDP}}(S) \le n + 1$ such that for every $\rho \ge 1$ and every
polyhedron $K$ with $S \subseteq K \subseteq S^{\rho - 1}$,

$$
\operatorname{xc}(K) \ge 2^{n / (8 \rho)} - 1 .
$$
```

The matrix $2 \operatorname{diag}(a) - a a^\top$ has the entries $1$, $-1$ and $0$. So moving a
point of $S \subseteq Q(n)$ by at most $\rho - 1$ in the $\ell_1$-norm changes the left side of
each inequality of $Q(n)$ by at most $\rho - 1$, and $S^{\rho - 1} \subseteq \rho\, Q(n)$. Then
$K$ lies between $\operatorname{COR}(n)$ and $\rho\, Q(n)$.

:::{admonition} Stronger than the paper
:class: tip

- **Theorems 5, 6, 8 and 10.** The bounds are $2^{n/(8\rho)}$ for the nonnegative rank and
  $2^{n/(8\rho)} - 1$ for the pairs, for every $\rho \ge 1$
  ([](#thm-approximation-limits-linear-programs-clique),
  [](#thm-approximation-limits-linear-programs-sdp)). They are those of the later paper of
  Braun and Pokutta, formalized in the entry
  [Common information and unique disjointness](../common-information-unique-disjointness/index.md).
  The paper has $2^{\Omega(n)}$ for constant $\rho$ and
  $2^{\Omega(n^{1 - 2\beta})}$ for $\rho = O(n^\beta)$ with $\beta \lt 1/2$.
- **Proposition 3.** The bound is explicit, $(3/2)^{n-2} - 1$, and holds for every $\rho \ge 0$
  ([](#prop-approximation-limits-linear-programs-cut)); the paper has $2^{\Omega(n)}$ for
  $\rho \ge 1$.
:::

:::{note}
**Differences from the paper.**
- The nonnegative rank of the shifts of the unique disjointness matrix is bounded by
  $2^{n/(8\rho)}$, from the entry on common information and unique disjointness. The paper
  proves $2^{\Omega(n)}$ for constant $\rho$ and $2^{\Omega(n^{1 - 2\beta})}$ for
  $\rho = O(n^\beta)$ with $\beta \lt 1/2$ (Theorem 5), through its extension of Razborov's
  lemma (Lemma 4), which is not formalized. Theorems 5 and 6 of the paper are, with the better
  bound, Theorems 4.4 and 4.5 of that entry and are not repeated here.
- A $\rho$-approximate extended formulation is taken to be a polyhedron between $P$ and
  $\rho\, Q$. The paper defines it by the optimal values of the objective functions and notes
  that the two are equivalent; this equivalence is not formalized.
- Theorem 2 is stated for arbitrary right-hand sides and for the pair itself. The bounds
  $\operatorname{rank}_+ - 1 \le \operatorname{xc} \le \operatorname{rank}_+$ of Theorem 1 are
  included; the cases of equality of Theorem 1 are not.
- Proposition 3 has an explicit bound and holds for every $\rho \ge 0$. The paper passes to the
  cut cone and the correlation cone by homogenizing an extended formulation; here the
  homogeneous inequalities $\langle T_a, z \rangle \ge 0$ are used on the dilates directly.
- A graph on a subset of the ground set is a pair of a finite set $S$ and a graph on the ground
  set, of which only the adjacency inside $S$ is used.
- The lower bounds for pairs carry the summand $-1$ of the factorization theorem for pairs.
- In Lemma 9 only the existence of the set is stated. Theorem 10 holds for every set $K$; a set
  that is not a polyhedron has infinite extension complexity.
:::

## Coverage

This entry covers Theorem 2, Proposition 3, Lemma 7, Theorem 8, Lemma 9 and Theorem 10. Theorem
1 is the factorization theorem for pairs of the core, without its cases of equality. Theorems 5
and 6 are Theorems 4.4 and 4.5 of the entry on common information and unique disjointness. Not
covered are Lemma 4, the examples of linear encodings (metric traveling salesman problem,
maximum $k$-satisfiability) and Theorem 11, a result of Chan, Lee, Raghavendra and Steurer
[@chan2016approximate] that the paper quotes.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/ApproxLimitsLP/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/approximation-limits-linear-programs.md
```
