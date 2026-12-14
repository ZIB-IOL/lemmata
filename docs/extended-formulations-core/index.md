---
title: "Extended formulations: the core"
numbering:
  headings: false
---

```{include} ../_generated/provenance/extended-formulations-core.md
```

An extended formulation describes a polytope as the projection of a polyhedron in a larger space.
The polyhedron may have far fewer inequalities than the polytope has facets, and lower bounds on
the number of inequalities limit what linear programs can express. This entry defines the objects
of the theory once, for the entries of the archive on extended formulations: nonnegative and LP
factorizations of a matrix and their ranks, polyhedra, LP formulations, extensions and the
extension complexity, their semidefinite counterparts, optimization problems with their
formulations and reductions, the common information of a matrix with the calculus of entropies
it rests on, and symmetric formulations. It proves the facts that every argument in the area
starts from, among them the standard lower bounds on the nonnegative rank, and it contains the
objects that several entries share: the matrix of unique disjointness, the correlation polytope
and the cut polytope with their lower bounds, and perfect matchings. Entries import these
definitions instead of restating them.

The central result is the factorization theorem of @yannakakis1991expressing: the extension
complexity of a polytope is the nonnegative rank of its slack matrix. It is proved here in three
forms. The first is for matrices, as in the work of Braun, Pokutta and Zink [@braun2014affine] and
of Braun, Pokutta and Roy [@braun2015strong]. The second is for pairs of a polytope inside a
polyhedron, as in @pashkovich2012extended and in the work of Braun, Fiorini, Pokutta and Steurer
[@braun2015approximation]. The third is for polytopes, as in @fiorini2015exponential. All three
rest on Farkas' lemma, which is proved first, by the algebraic argument of @bartl2008short. The
same three forms hold for semidefinite formulations, with the PSD rank of @gouveia2013lifts; they
rest on a Farkas lemma for spectrahedra. Numbers of results in the cited papers refer to their
arXiv versions.

Three conventions hold throughout. Matrices have real entries, and their rows and columns are
indexed by arbitrary sets, which need not be finite. A polyhedron is cut out of an affine
subspace by finitely many inequalities; the equations of the subspace are free, and the size of
a formulation is its number of inequalities. Ranks and complexities take values in the natural
numbers with a top element $\infty$, which is the value when no factorization or extension
exists.

## Linear inequalities

```{prf:theorem} Farkas' lemma
:label: thm-extended-formulations-core-farkas
:nonumber:

Let $a_1, \dots, a_n$ and $c$ be linear functionals on a vector space over an ordered field. If
$c(x) \le 0$ for every $x$ with $a_i(x) \le 0$ for all $i$, then $c = \sum_i t_i a_i$ for some
$t_1, \dots, t_n \ge 0$.
```

The space may have any dimension, and no topology is involved. The proof is by induction on $n$.
If the condition already holds without $a_n$, the induction hypothesis applies. Otherwise some
$z$ has $a_i(z) \le 0$ for $i \lt n$ and $c(z) \gt 0$, hence $a_n(z) \gt 0$, and we may scale $z$
so that $a_n(z) = 1$. The functionals $a_i' = a_i - a_i(z)\, a_n$ and $c' = c - c(z)\, a_n$ vanish
at $z$ and satisfy the condition for $n - 1$ functionals, because $a_i'(x) = a_i(x - a_n(x) z)$.
So $c' = \sum_{i \lt n} t_i a_i'$, and the coefficient of $a_n$ in the resulting expression for
$c$ is $c(z) - \sum_{i \lt n} t_i a_i(z) \ge c(z) \gt 0$. The
[Frank–Wolfe core](../frank-wolfe-core/index.md) states the lemma in its other form, as the
separation of a point from a finitely generated cone in a finite-dimensional normed space.

```{prf:theorem} Farkas' lemma, affine form
:label: thm-extended-formulations-core-affine-farkas
:nonumber:

Let $s_1, \dots, s_n$ and $w$ be affine functions on a vector space over an ordered field. If the
polyhedron $\{x : s_i(x) \ge 0 \text{ for all } i\}$ is nonempty and $w \ge 0$ on it, then
$w = t_0 + \sum_i t_i s_i$ for some $t_0, t_1, \dots, t_n \ge 0$.
```

```{prf:theorem} Farkas' lemma, affine form with equations
:label: thm-extended-formulations-core-affine-farkas-on
:nonumber:

Let $L$ be an affine subspace. If the polyhedron $\{x \in L : s_i(x) \ge 0 \text{ for all } i\}$
is nonempty and $w \ge 0$ on it, then $w(x) = t_0 + \sum_i t_i s_i(x)$ for all $x \in L$, for some
$t_0, t_1, \dots, t_n \ge 0$.
```

For a point $x_0$ of the polyhedron, the functions $(y, r) \mapsto r\, s_i(x_0 + y/r)$ extend to
linear functionals on pairs of a direction $y$ of $L$ and a number $r$. The affine form is
Farkas' lemma for these functionals and the functional $(y, r) \mapsto r$. Nonemptiness is used
for the pairs with $r = 0$: these are directions along which the polyhedron is unbounded, and
$w$ cannot decrease along them.

```{prf:theorem} Infeasible systems
:label: thm-extended-formulations-core-infeasible
:nonumber:

The system $s_i(x) \ge 0$, $i = 1, \dots, n$, has no solution if and only if
$\sum_i t_i s_i = -1$ for some $t_1, \dots, t_n \ge 0$.
```

```{prf:theorem} Linear programming duality
:label: thm-extended-formulations-core-duality
:nonumber:

Let $s_1, \dots, s_n$ and $w$ be affine functions on a real vector space. If the polyhedron
$\{x : s_i(x) \ge 0 \text{ for all } i\}$ is nonempty and $w$ is bounded below on it, then there
are a point $x^\star$ of the polyhedron and $t_1, \dots, t_n \ge 0$ with

$$
w(x) = w(x^\star) + \sum_i t_i s_i(x) \qquad \text{for all } x .
$$
```

So $x^\star$ minimizes $w$ over the polyhedron, the multipliers $t$ are an optimal dual solution,
and $t_i s_i(x^\star) = 0$ for all $i$. For the proof let $\beta$ be the infimum of $w$ over the
polyhedron. The affine form gives $w - \beta = t_0 + \sum_i t_i s_i$, and $t_0 = 0$ because
$\beta$ is the infimum. If no point of the polyhedron had $t_i s_i(x) = 0$ for all $i$, a
certificate of infeasibility would bound $w - \beta$ away from $0$ on the polyhedron.

## Nonnegative rank and LP rank

```{prf:definition} Nonnegative factorization
:label: def-extended-formulations-core-nonneg-factorization
:nonumber:

A *nonnegative factorization* of a matrix $M$ consists of entrywise nonnegative matrices $T$ and
$U$ with $M = TU$, where the columns of $T$ and the rows of $U$ are indexed by a finite set. The
number of elements of this set is the *size* of the factorization.
```

```{prf:definition} LP factorization
:label: def-extended-formulations-core-lp-factorization
:nonumber:

An *LP factorization* of $M$ consists of entrywise nonnegative matrices $T$ and $U$ and a
nonnegative vector $\mu$ with $M = TU + \mu \mathbb{1}^\top$, that is,
$M_{ij} = \sum_k T_{ik} U_{kj} + \mu_i$. The shift $\mu$ does not count towards the size.
```

```{prf:definition} Nonnegative rank
:label: def-extended-formulations-core-nonneg-rank
:nonumber:

The *nonnegative rank* $\operatorname{rank}_+ M$ is the least size of a nonnegative factorization
of $M$.
```

```{prf:definition} LP rank
:label: def-extended-formulations-core-lp-rank
:nonumber:

The *LP rank* $\operatorname{rank}_{\mathrm{LP}} M$ is the least size of an LP factorization of
$M$.
```

Both ranks are $\infty$ for a matrix with a negative entry. The next two statements connect the
ranks, which are defined through factorizations indexed by $\{1, \dots, r\}$, with factorizations
indexed by any finite set.

```{prf:proposition} The nonnegative rank through factorizations
:label: prop-extended-formulations-core-nonneg-rank-spec
:nonumber:

$\operatorname{rank}_+ M \le r$ if and only if $M$ has a nonnegative factorization indexed by
$\{1, \dots, r\}$. A nonnegative factorization of $M$ indexed by a finite set $K$ gives
$\operatorname{rank}_+ M \le |K|$.
```

```{prf:proposition} The LP rank through factorizations
:label: prop-extended-formulations-core-lp-rank-spec
:nonumber:

$\operatorname{rank}_{\mathrm{LP}} M \le r$ if and only if $M$ has an LP factorization indexed by
$\{1, \dots, r\}$. An LP factorization of $M$ indexed by a finite set $K$ gives
$\operatorname{rank}_{\mathrm{LP}} M \le |K|$.
```

```{prf:proposition} LP rank and nonnegative rank
:label: prop-extended-formulations-core-lp-rank-bounds
:nonumber:

$\operatorname{rank}_{\mathrm{LP}} M \le \operatorname{rank}_+ M \le
\operatorname{rank}_{\mathrm{LP}} M + 1$.
```

A nonnegative factorization is an LP factorization without shift, and the shift
$\mu \mathbb{1}^\top$ is one more nonnegative factor.

```{prf:proposition} Submatrices
:label: prop-extended-formulations-core-submatrix
:nonumber:

Selecting rows and columns of $M$ increases neither $\operatorname{rank}_+$ nor
$\operatorname{rank}_{\mathrm{LP}}$. Rows and columns may be repeated.
```

```{prf:lemma} Absorbing the shift
:label: lem-extended-formulations-core-absorb
:nonumber:

Let $M = TU + \mu \mathbb{1}^\top$ be an LP factorization. Suppose that two rows $i_1$, $i_2$ of
$M$ have a zero entry each and that $M_{i_1 j} + M_{i_2 j} = c \gt 0$ for all $j$. Then

$$
M = T' U \qquad \text{with} \qquad T'_{ik} = T_{ik} + \mu_i\, \frac{T_{i_1 k} + T_{i_2 k}}{c}
$$

is a nonnegative factorization of the same size.
```

A row with a zero entry has $\mu_i = 0$. So the two rows add up to
$c\, \mathbb{1}^\top = (T_{i_1} + T_{i_2})\, U$, which writes the row of ones as a nonnegative
combination of the rows of $U$.

```{prf:proposition} Rows with a constant sum
:label: prop-extended-formulations-core-rows-constant-sum
:nonumber:

If two rows of $M$ add up to a constant and one of them is not constant, then
$\operatorname{rank}_{\mathrm{LP}} M = \operatorname{rank}_+ M$.
```

Here no zero entries are needed. In an LP factorization $M = TU + \mu \mathbb{1}^\top$ the two
rows give $(T_{i_1} + T_{i_2})\, U = (c - \mu_{i_1} - \mu_{i_2})\, \mathbb{1}^\top$. The constant
on the right is nonnegative, and it is not zero: otherwise $T_{i_1} U = 0$, and the row $i_1$ of
$M$ would be the constant $\mu_{i_1}$. So the row of ones is again a nonnegative combination of
the rows of $U$, and the shift is absorbed as in [](#lem-extended-formulations-core-absorb), with
$c - \mu_{i_1} - \mu_{i_2}$ in place of $c$. For the slack matrix of a pair this is the case of
an outer polyhedron with two inequalities $\alpha \le \langle u, x \rangle \le \beta$ for which
$\langle u, x \rangle$ is not constant on the inner polytope, for example of an outer polytope
that is a box; then the extension complexity of the pair is the nonnegative rank of the slack
matrix ([](#thm-extended-formulations-core-sandwich)).

A nonnegative factorization of size $k$ writes $M$ as a sum of $k$ nonnegative matrices of rank
one: $M_{ij} = \sum_{l=1}^{k} a_l(i)\, b_l(j)$ with nonnegative functions $a_l$ on the rows and
$b_l$ on the columns, the columns of $T$ and the rows of $U$. Several entries construct their
factorizations summand by summand. For them the Lean development has this *bundled form*: the
structure `NonnegativeFactorization M k` carries the functions $a_l$ and $b_l$, their
nonnegativity and the equation, for a matrix $M$ that is given as a function of a row and a
column.

```{prf:proposition} The rank through bundled factorizations
:label: prop-extended-formulations-core-bundled-rank
:nonumber:

Let $M$ be a real matrix and $k$ a natural number. Then $\operatorname{rank}_+ M \le k$ if and
only if there are $k$ pairs of a nonnegative function on the rows and a nonnegative function on
the columns whose products add up to $M$. A bound that holds for the number of summands of every
such decomposition is a lower bound on $\operatorname{rank}_+ M$. If a decomposition exists,
then $\operatorname{rank}_+ M$ is finite and there is a decomposition with
$\operatorname{rank}_+ M$ summands.
```

The bundled form is used by the entries
[Nonnegative rank of the spanning-tree slack matrix](../spanning-tree-min-split/index.md),
[LP hardness of approximation for polynomial-time solvable problems](../lp-hardness-in-p/index.md)
and
[Common information and hyperplane separation are incomparable](../common-information-hsb/index.md).

## The algebra of the two ranks

```{prf:proposition} Rank
:label: prop-extended-formulations-core-rank-le
:nonumber:

$\operatorname{rank} M \le \operatorname{rank}_+ M$ for a real matrix $M$ with finitely many
columns.
```

```{prf:proposition} Rows and columns
:label: prop-extended-formulations-core-nonneg-rank-le-card
:nonumber:

An entrywise nonnegative matrix has nonnegative rank at most its number of rows and at most its
number of columns.
```

```{prf:proposition} Transposition
:label: prop-extended-formulations-core-transpose
:nonumber:

$\operatorname{rank}_+ M^\top = \operatorname{rank}_+ M$.
```

The LP rank treats rows and columns differently, because the shift is added to the rows.

```{prf:proposition} Sums
:label: prop-extended-formulations-core-rank-add
:nonumber:

$\operatorname{rank}_+ (M + N) \le \operatorname{rank}_+ M + \operatorname{rank}_+ N$ and
$\operatorname{rank}_{\mathrm{LP}} (M + N) \le \operatorname{rank}_{\mathrm{LP}} M +
\operatorname{rank}_{\mathrm{LP}} N$.
```

```{prf:proposition} Products and the nonnegative rank
:label: prop-extended-formulations-core-nonneg-rank-mul
:nonumber:

For entrywise nonnegative matrices $A$ and $B$,
$\operatorname{rank}_+ (AM) \le \operatorname{rank}_+ M$ and
$\operatorname{rank}_+ (MB) \le \operatorname{rank}_+ M$.
```

```{prf:proposition} Products and the LP rank
:label: prop-extended-formulations-core-lp-rank-mul
:nonumber:

For entrywise nonnegative matrices $A$ and $B$,
$\operatorname{rank}_{\mathrm{LP}} (AM) \le \operatorname{rank}_{\mathrm{LP}} M$, and
$\operatorname{rank}_{\mathrm{LP}} (MB) \le \operatorname{rank}_{\mathrm{LP}} M$ if every column
of $B$ sums to one.
```

With $M = TU + \mu \mathbb{1}^\top$ the products are $AM = (AT)U + (A\mu)\mathbb{1}^\top$ and
$MB = T(UB) + \mu\, \mathbb{1}^\top B$, and $\mathbb{1}^\top B = \mathbb{1}^\top$ when the columns
of $B$ sum to one. These rules are what reductions between optimization problems use: the rows
of the slack matrix of one problem are nonnegative combinations of those of another, and its
columns are convex combinations [@braun2014affine].

```{prf:proposition} Kronecker products
:label: prop-extended-formulations-core-kronecker
:nonumber:

$\operatorname{rank}_+ (M \otimes N) \le \operatorname{rank}_+ M \cdot \operatorname{rank}_+ N$.
```

```{prf:proposition} Hadamard products
:label: prop-extended-formulations-core-hadamard
:nonumber:

$\operatorname{rank}_+ (M \circ N) \le \operatorname{rank}_+ M \cdot \operatorname{rank}_+ N$ for
the entrywise product of two matrices of the same shape.
```

```{prf:proposition} Scaling
:label: prop-extended-formulations-core-scale
:nonumber:

Multiplying the rows and the columns of $M$ by nonnegative numbers does not increase
$\operatorname{rank}_+ M$.
```

So scaling by positive numbers leaves the nonnegative rank unchanged. In particular the
nonnegative rank of a slack matrix does not depend on the scaling of the inequalities.

```{prf:proposition} Rank zero and rank one
:label: prop-extended-formulations-core-rank-small
:nonumber:

$\operatorname{rank}_+ M = 0$ if and only if $M = 0$, and $\operatorname{rank}_+ M \le 1$ if and
only if $M = u v^\top$ for nonnegative vectors $u$ and $v$.
```

## LP formulations of a matrix

```{prf:definition} Polyhedron
:label: def-extended-formulations-core-polyhedron
:nonumber:

For an affine subspace $L$ of a real vector space and affine functions $s_k$, indexed by a set
$K$, the *polyhedron* of $L$ and $s$ is $\{x \in L : s_k(x) \ge 0 \text{ for all } k \in K\}$.
```

```{prf:definition} LP formulation of a matrix
:label: def-extended-formulations-core-lp-formulation
:nonumber:

An *LP formulation* of a matrix $M$ consists of a polyhedron, a point $p_j$ of the polyhedron for
every column $j$, and an affine function $w_i$ for every row $i$ that is nonnegative on the
polyhedron, such that $w_i(p_j) = M_{ij}$. Its *size* is the number of inequalities of the
polyhedron.
```

In the terms of Braun, Pokutta and Roy [@braun2015strong] the matrix is a nonnegativity problem
and the formulation is an LP proof of it: the polyhedron certifies that all entries are
nonnegative. Formulations of optimization problems, with solutions as columns and instances as
rows of the slack matrix, are treated in the section on optimization problems below.

```{prf:theorem} From a formulation to a factorization
:label: thm-extended-formulations-core-formulation-factorization
:nonumber:

Let $M$ have an LP formulation with polyhedron $\{x \in L : s_k(x) \ge 0,\ k \in K\}$, $K$
finite, and points $p_j$. Then $M = TU + \mu \mathbb{1}^\top$ is an LP factorization for
$U_{kj} = s_k(p_j)$ and some $T$ and $\mu$.
```

By the affine form of Farkas' lemma, $w_i = \mu_i + \sum_k T_{ik} s_k$ on $L$ with nonnegative
coefficients. Evaluating at $p_j$ gives the factorization.

```{prf:theorem} From a factorization to a formulation
:label: thm-extended-formulations-core-factorization-formulation
:nonumber:

Let $M = TU + \mu \mathbb{1}^\top$ be an LP factorization indexed by $K$. The nonnegative orthant
of $\mathbb{R}^K$, the columns of $U$ as points and the functions
$w_i(x) = \sum_k T_{ik} x_k + \mu_i$ form an LP formulation of $M$.
```

```{prf:theorem} Formulation complexity
:label: thm-extended-formulations-core-formulation-complexity
:nonumber:

$\operatorname{rank}_{\mathrm{LP}} M \le r$ if and only if $M$ has an LP formulation with $r$
inequalities in some $\mathbb{R}^d$.
```

This is the factorization theorem of Braun, Pokutta and Roy [@braun2015strong, Theorem 2.20], and
the matrix form of the one of @braun2014affine [Theorem 3.5]: the least size of an LP formulation
is a property of the matrix, its LP rank. The first direction holds for formulations in any real
vector space.

## Extensions

```{prf:definition} Slack matrix
:label: def-extended-formulations-core-slack-matrix
:nonumber:

The *slack matrix* of points $v_j$ and affine functions $h_i$ has the entries $h_i(v_j)$. For
$h_i(x) = b_i - \langle a_i, x \rangle$ the entry is the slack of the point $v_j$ in the
inequality $\langle a_i, x \rangle \le b_i$.
```

```{prf:definition} Extension
:label: def-extended-formulations-core-extension
:nonumber:

An *extension* of a set $P$ is a polyhedron in a real vector space together with an affine map
$\pi$ whose image of the polyhedron is $P$. Its *size* is the number of inequalities of the
polyhedron.
```

```{prf:definition} Sets with an extension of size r
:label: def-extended-formulations-core-has-extension
:nonumber:

A set $P$ *has an extension of size $r$* if it has an extension with $r$ inequalities whose
polyhedron lies in some $\mathbb{R}^d$.
```

```{prf:definition} Extension complexity
:label: def-extended-formulations-core-xc
:nonumber:

The *extension complexity* $\operatorname{xc}(P)$ is the least $r$ such that $P$ has an extension
of size $r$.
```

```{prf:definition} Extension complexity of a pair
:label: def-extended-formulations-core-xc-pair
:nonumber:

For sets $P \subseteq Q$, the extension complexity $\operatorname{xc}(P, Q)$ of the pair is the
least $\operatorname{xc}(K)$ over all sets $K$ with $P \subseteq K \subseteq Q$.
```

```{prf:proposition} The extension complexity through extensions
:label: prop-extended-formulations-core-xc-spec
:nonumber:

$\operatorname{xc}(P) \le r$ if and only if $P$ has an extension of size $r$. An extension of $P$
whose polyhedron lies in a finite-dimensional space and has finitely many inequalities, indexed by
$K$, gives $\operatorname{xc}(P) \le |K|$.
```

```{prf:theorem} From an extension to a factorization
:label: thm-extended-formulations-core-extension-factorization
:nonumber:

Let the set $K$ have an extension with finitely many inequalities, indexed by a set $R$. If $K$
contains the points $v_j$ and the affine functions $h_i$ are nonnegative on $K$, then the slack
matrix $(h_i(v_j))$ has an LP factorization indexed by $R$.
```

Points of the polyhedron above the $v_j$ and the functions $h_i \circ \pi$ form an LP formulation
of the slack matrix.

```{prf:definition} The relaxation of a factorization
:label: def-extended-formulations-core-factor-relaxation
:nonumber:

For affine functions $h_i$, a matrix $T$ with columns indexed by a finite set $K$ and a vector
$\mu$, the *relaxation* is the set of all $x$ such that some $y \in \mathbb{R}^K$ with $y \ge 0$
satisfies $h_i(x) = \sum_k T_{ik} y_k + \mu_i$ for all $i$.
```

```{prf:theorem} From a factorization to an extension
:label: thm-extended-formulations-core-factorization-extension
:nonumber:

Let $(T, U, \mu)$ be an LP factorization, indexed by $K$, of the slack matrix of points $v_j$ and
affine functions $h_i$ in a finite-dimensional space. The relaxation of $h$, $T$ and $\mu$
contains all $v_j$, all $h_i$ are nonnegative on it, and it has an extension of size $|K|$.
```

For $h_i(x) = b_i - \langle a_i, x \rangle$ and $\mu = 0$ the relaxation is the projection of
$\{(x, y) : Ax + Ty = b,\ y \ge 0\}$, the extension in slack form of @yannakakis1991expressing.
The point $v_j$ lies in it with $y$ the $j$-th column of $U$.

```{prf:theorem} The factorization theorem for pairs
:label: thm-extended-formulations-core-sandwich
:nonumber:

For points $v_j$ and affine functions $h_i$ in a finite-dimensional real vector space, with
$P = \operatorname{conv}\{v_j\}$ and $Q = \{x : h_i(x) \ge 0 \text{ for all } i\}$,

$$
\operatorname{xc}(P, Q) = \operatorname{rank}_{\mathrm{LP}} \bigl(h_i(v_j)\bigr) .
$$
```

Neither family has to be finite. If some $h_i(v_j)$ is negative, then $P \not\subseteq Q$, and
both sides are $\infty$. With the bounds between the two ranks this is the theorem of
@pashkovich2012extended and of Braun, Fiorini, Pokutta and Steurer
[@braun2015approximation, Theorem 1]:
$\operatorname{rank}_+ S - 1 \le \operatorname{xc}(P, Q) \le \operatorname{rank}_+ S$ for the slack
matrix $S$ of the pair. The LP rank removes the ambiguity, as observed in @braun2014affine.

```{prf:theorem} The lower bound from a slack matrix, with the LP rank
:label: thm-extended-formulations-core-slack-lower-bound-lp
:nonumber:

If the set $K$ contains the points $v_j$ and the affine functions $h_i$ are nonnegative on $K$,
then $\operatorname{rank}_{\mathrm{LP}} \bigl(h_i(v_j)\bigr) \le \operatorname{xc}(K)$.
```

```{prf:theorem} The lower bound from a slack matrix
:label: thm-extended-formulations-core-slack-lower-bound
:nonumber:

Let $v_1, \dots, v_n$ be points, two of them distinct, and let the affine functions $h_i$ be
nonnegative at these points. Then

$$
\operatorname{rank}_+ \bigl(h_i(v_j)\bigr)
\le \operatorname{xc}(\operatorname{conv}\{v_1, \dots, v_n\}) .
$$
```

This is the form in which lower bounds are proved: the functions $h_i$ are any inequalities that
are valid for the polytope, and they need not describe it. To absorb the shift, take a linear
functional $u$ that is not constant on the points and add the two inequalities
$u \le \max_j u(v_j)$ and $u \ge \min_j u(v_j)$ to the family. Their rows in the slack matrix
have a zero entry each and add up to a positive constant, so the
[lemma on the shift](#lem-extended-formulations-core-absorb) applies.

```{prf:theorem} Yannakakis' theorem, with the LP rank
:label: thm-extended-formulations-core-yannakakis-lp
:nonumber:

If $P = \operatorname{conv}\{v_j\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ in a
finite-dimensional real vector space, then
$\operatorname{xc}(P) = \operatorname{rank}_{\mathrm{LP}} \bigl(h_i(v_j)\bigr)$.
```

```{prf:theorem} Yannakakis' theorem
:label: thm-extended-formulations-core-yannakakis
:nonumber:

Let $P = \operatorname{conv}\{v_1, \dots, v_n\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ in a
finite-dimensional real vector space, with two of the points distinct. Then

$$
\operatorname{xc}(P) = \operatorname{rank}_+ \bigl(h_i(v_j)\bigr) .
$$
```

This is the factorization theorem of @yannakakis1991expressing in the form of
@fiorini2015exponential [Theorem 3], for a polytope of dimension at least one and any of its
slack matrices. The polytope is given by both of its descriptions, so the equivalence of the two
descriptions of a polytope is not needed. For a single point the two sides can differ: its
extension complexity is $0$, and a slack matrix with a positive entry has nonnegative rank $1$.

## Rules for the extension complexity

```{prf:proposition} Affine images
:label: prop-extended-formulations-core-xc-image
:nonumber:

$\operatorname{xc}(g(P)) \le \operatorname{xc}(P)$ for every affine map $g$.
```

```{prf:proposition} Slices
:label: prop-extended-formulations-core-xc-slice
:nonumber:

$\operatorname{xc}(P \cap A) \le \operatorname{xc}(P)$ for every affine subspace $A$.
```

In particular a face of a polytope, the set where a valid inequality is tight, has at most the
extension complexity of the polytope. With the rule for affine images this is the monotonicity
used in the reductions between polytopes [@fiorini2015exponential, Lemma 9]:

```{prf:proposition} Faces and projections
:label: prop-extended-formulations-core-xc-face-projection
:nonumber:

$\operatorname{xc}\bigl(\pi(P \cap \{x : g(x) = 0\})\bigr) \le \operatorname{xc}(P)$ for
every affine function $g$ and every affine map $\pi$.
```

So a polytope with a face that projects onto $P'$ has at least the extension complexity of $P'$.

```{prf:proposition} Halfspaces
:label: prop-extended-formulations-core-xc-halfspace
:nonumber:

$\operatorname{xc}(P \cap \{x : g(x) \ge 0\}) \le \operatorname{xc}(P) + 1$ for every affine
function $g$.
```

```{prf:proposition} Products
:label: prop-extended-formulations-core-xc-product
:nonumber:

$\operatorname{xc}(P \times Q) \le \operatorname{xc}(P) + \operatorname{xc}(Q)$.
```

```{prf:proposition} Intersections
:label: prop-extended-formulations-core-xc-intersection
:nonumber:

$\operatorname{xc}(P \cap Q) \le \operatorname{xc}(P) + \operatorname{xc}(Q)$ for sets $P$ and
$Q$ in the same space.
```

The intersection is the image of the slice of $P \times Q$ by the diagonal.

```{prf:proposition} Polyhedra
:label: prop-extended-formulations-core-xc-polyhedron
:nonumber:

A polyhedron $\{x : h_i(x) \ge 0,\ i = 1, \dots, m\}$ in a finite-dimensional real vector space
has extension complexity at most $m$.
```

```{prf:proposition} Convex hulls
:label: prop-extended-formulations-core-xc-convex-hull
:nonumber:

$\operatorname{xc}(\operatorname{conv}\{v_1, \dots, v_n\}) \le n$: the convex hull is the image of
the simplex $\{\lambda \ge 0 : \sum_j \lambda_j = 1\}$.
```

```{prf:proposition} Faces of a convex hull
:label: prop-extended-formulations-core-convex-hull-face
:nonumber:

If the affine function $g$ is nonnegative at the points $v_j$, then

$$
\operatorname{conv}\{v_j\} \cap \{x : g(x) = 0\} = \operatorname{conv}\{v_j : g(v_j) = 0\} .
$$
```

So a face of a convex hull is the convex hull of the given points on it, whether or not they are
vertices.

```{prf:theorem} The convex hull of a union
:label: thm-extended-formulations-core-xc-convex-hull-union
:nonumber:

Let $P_1$ and $P_2$ be sets in a real vector space that contain no half-line: if
$x + t d \in P_i$ for all $t \ge 0$, then $d = 0$. Then

$$
\operatorname{xc}\bigl(\operatorname{conv}(P_1 \cup P_2)\bigr)
\le \operatorname{xc}(P_1) + \operatorname{xc}(P_2) + 2 .
$$
```

This is the extension of @balas1998disjunctive. Replace each extension
$\{y \in L_i : s_k(y) \ge 0\}$ by the cone over it, the set of all $(y, \lambda)$ with
$\lambda \ge 0$ that satisfy the homogenized equations and inequalities, and ask that
$\lambda_1 + \lambda_2 = 1$. A point of the cone with $\lambda > 0$ is $\lambda$ times a point
of the extension. A point with $\lambda = 0$ is a direction along which the extension is
unbounded; it projects to zero because $P_i$ contains no half-line. So the new polyhedron
projects onto the points $\lambda_1 x_1 + \lambda_2 x_2$ with $x_i \in P_i$, and it has one
inequality $\lambda_i \ge 0$ more for each of the two sets. Without the hypothesis the image
can be larger than the convex hull, which need not be closed.

```{prf:proposition} Polytopes contain no half-line
:label: prop-extended-formulations-core-convex-hull-no-half-line
:nonumber:

If $x + t d \in \operatorname{conv}\{v_1, \dots, v_n\}$ for all $t \ge 0$, then $d = 0$.
```

So the theorem applies to polytopes.

```{prf:proposition} Rules for pairs
:label: prop-extended-formulations-core-xc-pair-rules
:nonumber:

Let $P$ and $Q$ be sets in a real vector space.

1. If $P' \subseteq P$ and $Q \subseteq Q'$, then
   $\operatorname{xc}(P', Q') \le \operatorname{xc}(P, Q)$.
2. If $P \subseteq K \subseteq Q$, then $\operatorname{xc}(P, Q) \le \operatorname{xc}(K)$.
3. For every affine map $g$,
   $\operatorname{xc}(g(P), g(Q)) \le \operatorname{xc}(P, Q)$.
```

All three follow from the definition of the extension complexity of a pair as an infimum over
the sets in between, the third together with the rule for images. They are the rules behind
approximate extended formulations, where the outer set is a dilate of a relaxation
[@braun2015approximation].

## Lower bounds on the nonnegative rank

A lower bound on the extension complexity of a polytope is a lower bound on the nonnegative rank
of a slack matrix. The rank is one such bound. The bounds of this section use that the terms of
a nonnegative factorization cannot cancel.

```{prf:definition} Support
:label: def-extended-formulations-core-support
:nonumber:

The *support* of a matrix is the set of the positions $(i, j)$ of its nonzero entries.
```

```{prf:definition} Rectangle cover
:label: def-extended-formulations-core-rectangle-cover
:nonumber:

A *rectangle* is a product $A \times B$ of a set $A$ of rows and a set $B$ of columns. A
*rectangle cover* of a set $S$ of positions is a finite family of rectangles that lie in $S$ and
whose union is $S$.
```

```{prf:definition} Rectangle covering number
:label: def-extended-formulations-core-rectangle-cover-number
:nonumber:

The *rectangle covering number* of a set of positions is the least number of rectangles in a
rectangle cover of it.
```

```{prf:proposition} The rectangle covering number through covers
:label: prop-extended-formulations-core-rectangle-cover-spec
:nonumber:

The rectangle covering number of $S$ is at most $r$ if and only if $S$ has a rectangle cover
indexed by $\{1, \dots, r\}$. A rectangle cover of $S$ indexed by a finite set $K$ shows that the
rectangle covering number is at most $|K|$.
```

```{prf:theorem} The rectangles of a factorization
:label: thm-extended-formulations-core-factorization-cover
:nonumber:

Let $M = TU$ be a nonnegative factorization indexed by $K$. The rectangles
$\{i : T_{ik} \gt 0\} \times \{j : U_{kj} \gt 0\}$, $k \in K$, form a rectangle cover of the
support of $M$.
```

The rectangle of $k$ is the support of the $k$-th term $T_{\cdot k} U_{k \cdot}$ of the
factorization. A term is at most $M$ entrywise, so its support lies in that of $M$, and a
positive entry of $M$ needs a positive term.

```{prf:theorem} The rectangle covering bound
:label: thm-extended-formulations-core-rectangle-cover-bound
:nonumber:

The nonnegative rank of a matrix is at least the rectangle covering number of its support.
```

This is the bound of @yannakakis1991expressing; the logarithm of the rectangle covering number is
the nondeterministic communication complexity of the support
[@fiorini2015exponential, Theorem 4]. It only sees which entries vanish.

```{prf:definition} Fooling set
:label: def-extended-formulations-core-fooling-set
:nonumber:

A *fooling set* for a set $S$ of positions is a subset $F \subseteq S$ such that for any two
different positions $(i, j)$ and $(i', j')$ of $F$, one of $(i, j')$ and $(i', j)$ is not in $S$.
```

```{prf:theorem} The fooling set bound
:label: thm-extended-formulations-core-fooling-set
:nonumber:

The rectangle covering number of $S$ is at least the number of elements of a fooling set for $S$.
```

A rectangle inside $S$ that contains $(i, j)$ and $(i', j')$ also contains $(i, j')$ and
$(i', j)$. So it contains at most one position of a fooling set.

```{prf:theorem} The weighted covering bound
:label: thm-extended-formulations-core-weighted-cover
:nonumber:

Let $w$ be nonnegative weights on the positions of a finite matrix, and let every rectangle
inside $S$ have weight at most $c$. If $S$ has a rectangle cover with $r$ rectangles, then
$w(S) \le r c$.
```

With the weights $1$ on a subset $S'$ of $S$ and $0$ elsewhere, a rectangle cover has at least
$|S'| / c$ rectangles when no rectangle inside $S$ contains more than $c$ positions of $S'$. This
is how @kaibel2015short bound the rectangle covering number of the unique disjointness matrix.

```{prf:theorem} The hyperplane separation bound
:label: thm-extended-formulations-core-hyperplane-separation
:nonumber:

Let $M$ be a finite matrix with a nonnegative factorization of size $r$ and entries at most $m$.
Let $W$ be a real matrix of the same shape whose entries sum to at most $\alpha$ over every
rectangle. Then

$$
\sum_{i, j} W_{ij} M_{ij} \le \alpha\, m\, r .
$$
```

This is the bound of @rothvoss2013matching,
$\operatorname{rank}_+ M \ge \langle W, M \rangle / (\alpha \|M\|_\infty)$. Unlike the rectangle
covering bound it uses the values of the entries, and $W$ may have negative entries. For the
proof, each term $u v^\top$ of the factorization has entries at most $m$, so
$\max_i u_i \cdot \max_j v_j \le m$. The pairing of $W$ with $x y^\top$ is linear in $x$ and in
$y$, so over $0 \le x \le \max_i u_i$ and $0 \le y \le \max_j v_j$ it is largest at vectors with
entries $0$ or the maximum, where it is $\max_i u_i \cdot \max_j v_j$ times a sum of $W$ over a
rectangle.

```{prf:theorem} The logarithmic bound
:label: thm-extended-formulations-core-logarithmic-bound
:nonumber:

A matrix of LP rank at most $r$ has at most $2^r$ columns with pairwise different zero patterns.
```

In an LP factorization $M = TU + \mu \mathbb{1}^\top$ with $r$ terms the entry $M_{ij}$ vanishes
exactly if $\mu_i = 0$ and $T_{ik} = 0$ for all $k$ with $U_{kj} \gt 0$. So the zero pattern of
the column $j$ is determined by the set of the indices $k$ with $U_{kj} \gt 0$, one of $2^r$
sets.

```{prf:corollary} The number of vertices
:label: cor-extended-formulations-core-vertex-count
:nonumber:

Let a set $K$ have an extension with $r$ inequalities, and let $h_i$ be affine functions that
are nonnegative on $K$. Then at most $2^r$ points of $K$ have pairwise different sets of tight
inequalities $h_i(x) = 0$. In particular a polytope with an extension with $r$ inequalities has
at most $2^r$ vertices.
```

The LP rank of the slack matrix of the points with respect to the functions $h_i$ is at most
$r$, and two different vertices of a polytope lie on different sets of facets. This is the
bound of @goemans2015smallest, who used it for the permutahedron.

```{prf:corollary} Rectangle covers of a slack matrix
:label: cor-extended-formulations-core-slack-cover
:nonumber:

Let $v_j$ be finitely many points, two of them distinct, and let $h_i$ be affine functions with
$h_i(v_j) \ge 0$ for all $i$ and $j$. Then the support of the slack matrix $(h_i(v_j))$ has a
rectangle cover with at most $\operatorname{xc}(\operatorname{conv}\{v_j\})$ rectangles.
```

This combines the rectangle covering bound with the lower bound from a slack matrix. A direct
argument through the faces of an extension with $r$ inequalities gives a cover with $r + 1$
rectangles: for each $h_i$ take the face of the extension on which $h_i$ vanishes; an inequality
of the extension that is tight on the whole face and positive at a lifted point $v_j$ shows
$h_i(v_j) \gt 0$, which gives $r$ rectangles, and one more rectangle takes the rows whose face is
empty.

```{prf:definition} Dominated decomposition
:label: def-extended-formulations-core-dominated-decomposition
:nonumber:

A *dominated decomposition* of a matrix $M$ writes $M = \sum_{k \in K} w_k\, u_k v_k^\top$ with
finitely many weights $w_k \ge 0$ and nonnegative vectors $u_k$ and $v_k$ such that
$u_k v_k^\top \le M$ entrywise.
```

```{prf:definition} Self-scaled bound
:label: def-extended-formulations-core-self-scaled
:nonumber:

The *self-scaled bound* $\tau_+(M)$ of a matrix $M$ is the infimum of the total weight
$\sum_k w_k$ over all dominated decompositions of $M$, and $\infty$ if there is none.
```

This is the self-scaled bound of @fawzi2015self: $\tau_+(M)$ is the least $t$ with
$M \in t \operatorname{conv} \{R : \operatorname{rank} R \le 1,\ 0 \le R \le M\}$. It uses the
values of the entries, and it does not change when rows or columns are scaled by positive
numbers.

```{prf:proposition} The self-scaled bound through decompositions
:label: prop-extended-formulations-core-self-scaled-spec
:nonumber:

A dominated decomposition of $M$ indexed by a finite set shows that $\tau_+(M)$ is at most its
total weight. If every dominated decomposition of $M$ has total weight at least $b$, then
$\tau_+(M) \ge b$.
```

```{prf:theorem} The self-scaled bound and the nonnegative rank
:label: thm-extended-formulations-core-self-scaled-le-nonneg-rank
:nonumber:

The self-scaled bound of a matrix is at most its nonnegative rank.
```

A nonnegative factorization $M = \sum_{k=1}^r u_k v_k^\top$ is a dominated decomposition with
unit weights, since each term is at most the sum.

```{prf:theorem} The weighted bound for the self-scaled bound
:label: thm-extended-formulations-core-self-scaled-weighted
:nonumber:

Let finitely many positive entries $M_{i_x j_x}$, $x \in \Omega$, carry weights $w_x \ge 0$ such
that the entries in every rectangle on which $M$ is positive carry total weight at most $c$. Then
$\sum_x w_x \le c\, \tau_+(M)$.
```

A term $u_k v_k^\top$ of a dominated decomposition is supported on the rectangle
$\{i : u_{k,i} \gt 0\} \times \{j : v_{k,j} \gt 0\}$, on which $M$ is positive. At a positive entry
$M_{ij} = \sum_k w_k u_{k,i} v_{k,j}$ every term is at most $M_{ij}$, so the terms that do not
vanish there have total weight at least $1$. Summing over the weighted entries gives
$\sum_x w_x \le \sum_k w_k \cdot c$. By linear programming duality the best such bound is the
fractional rectangle covering number of the support, so the self-scaled bound is at least this
number [@fawzi2015self].

```{prf:corollary} The self-scaled bound of a slack matrix
:label: cor-extended-formulations-core-self-scaled-slack
:nonumber:

Let $v_j$ be finitely many points, two of them distinct, and let $h_i$ be affine functions with
$h_i(v_j) \ge 0$ for all $i$ and $j$. Then the self-scaled bound of the slack matrix
$(h_i(v_j))$ is at most $\operatorname{xc}(\operatorname{conv}\{v_j\})$.
```

The self-scaled bound, the corollaries on slack matrices and the weighted bound were added in
the context of the entry
[A superquadratic lower bound on the extension complexity of the spanning tree polytope](../spanning-tree-xc-lower-bound/index.md),
which shows that the self-scaled bound of the subtour slack matrix of the spanning tree polytope
is of order $n^2 \log n$.

## Farkas' lemma for spectrahedra

The semidefinite side replaces the nonnegative orthant by the cone of positive semidefinite
matrices. Matrices are real, and a positive semidefinite matrix is symmetric.

```{prf:definition} Spectrahedron
:label: def-extended-formulations-core-spectrahedron
:nonumber:

For an affine subspace $L$ of a real vector space and an affine map $G$ into the matrices indexed
by a finite set $K$, the *spectrahedron* of $L$ and $G$ is
$\{x \in L : G(x) \succeq 0\}$. Its *size* is $|K|$.
```

```{prf:theorem} Farkas' lemma for spectrahedra
:label: thm-extended-formulations-core-sdp-farkas
:nonumber:

Let the spectrahedron $\{x \in L : G(x) \succeq 0\}$ be nonempty, and let the affine function $w$
be nonnegative on it. Then there are a positive semidefinite matrix $T$ and a number $t_0 \ge 0$
with

$$
w(x) = \operatorname{tr}\bigl(T\, G(x)\bigr) + t_0
\qquad \text{for all points } x \text{ of the spectrahedron.}
$$
```

For polyhedra the certificate of the affine form of Farkas' lemma holds on all of $L$. For
spectrahedra a certificate on all of $L$ needs a strictly feasible point, a point where $G$ is
positive definite. The theorem asks for no such point, and its certificate holds on the
spectrahedron, which is what the factorization theorem uses.

The proof first reduces to a strictly feasible point. Let $x_0$ be a point of the spectrahedron
for which the kernel of $G(x_0)$ has the smallest dimension. For every other point $x$ the kernel
of $G$ at the midpoint of $x_0$ and $x$ is the intersection of the two kernels, so the kernel of
$G(x_0)$ lies in that of $G(x)$. Let the columns of $B$ be orthonormal eigenvectors of $G(x_0)$
for its positive eigenvalues. Then $B^\top G(x_0) B$ is a positive diagonal matrix, and
$G(x) = B\,(B^\top G(x) B)\,B^\top$ on the spectrahedron. On the affine subspace of all $x \in L$
with this property and $G(x)$ symmetric, the spectrahedron is the set where the smaller matrix
$B^\top G(x) B$ is positive semidefinite, and $x_0$ is strictly feasible for it. This is the facial
reduction of @borwein1981regularizing.

With a strictly feasible point the certificate is an extension of a positive functional. The
homogenization $(y, r) \mapsto r\, w(x_0 + y/r)$ is a linear functional on the pairs of a
direction $y$ of $L$ and a number $r$, and it is nonnegative where $r \ge 0$ and the homogenized
matrix has a nonnegative quadratic form. By the extension theorem of M. Riesz it extends to a
linear functional on the triples of a direction, a number and a matrix that is nonnegative
whenever the number is nonnegative and the matrix has a nonnegative quadratic form. The theorem
needs every matrix to be dominated by a multiple of $G(x_0)$, which holds because $G(x_0)$ is
positive definite. The matrix part of the extension is the trace against $T$.

```{prf:lemma} The trace of a product
:label: lem-extended-formulations-core-trace-mul
:nonumber:

$\operatorname{tr}(AB) \ge 0$ for positive semidefinite matrices $A$ and $B$ of the same size.
```

## PSD rank and SDP rank

```{prf:definition} PSD factorization
:label: def-extended-formulations-core-psd-factorization
:nonumber:

A *PSD factorization* of a matrix $M$ consists of positive semidefinite matrices $A_i$ for the
rows and $B_j$ for the columns, all indexed by the same finite set $K$, with
$M_{ij} = \operatorname{tr}(A_i B_j)$. Its *size* is $|K|$.
```

```{prf:definition} SDP factorization
:label: def-extended-formulations-core-sdp-factorization
:nonumber:

An *SDP factorization* of $M$ consists of positive semidefinite matrices $A_i$ and $B_j$ and a
nonnegative vector $\mu$ with $M_{ij} = \operatorname{tr}(A_i B_j) + \mu_i$. The shift $\mu$ does
not count towards the size.
```

```{prf:definition} PSD rank
:label: def-extended-formulations-core-psd-rank
:nonumber:

The *PSD rank* $\operatorname{rank}_{\mathrm{psd}} M$ is the least size of a PSD factorization
of $M$.
```

```{prf:definition} SDP rank
:label: def-extended-formulations-core-sdp-rank
:nonumber:

The *SDP rank* $\operatorname{rank}_{\mathrm{SDP}} M$ is the least size of an SDP factorization
of $M$.
```

These are the definitions of @fiorini2015exponential and @braun2014affine. The two ranks relate
to each other as the nonnegative rank and the LP rank do, and the next statements are the
counterparts of those for the linear ranks.

```{prf:proposition} The PSD rank through factorizations
:label: prop-extended-formulations-core-psd-rank-spec
:nonumber:

$\operatorname{rank}_{\mathrm{psd}} M \le r$ if and only if $M$ has a PSD factorization by
$r \times r$ matrices. A PSD factorization by matrices indexed by a finite set $K$ gives
$\operatorname{rank}_{\mathrm{psd}} M \le |K|$.
```

```{prf:proposition} The SDP rank through factorizations
:label: prop-extended-formulations-core-sdp-rank-spec
:nonumber:

$\operatorname{rank}_{\mathrm{SDP}} M \le r$ if and only if $M$ has an SDP factorization by
$r \times r$ matrices. An SDP factorization by matrices indexed by a finite set $K$ gives
$\operatorname{rank}_{\mathrm{SDP}} M \le |K|$.
```

```{prf:proposition} SDP rank and PSD rank
:label: prop-extended-formulations-core-sdp-rank-bounds
:nonumber:

$\operatorname{rank}_{\mathrm{SDP}} M \le \operatorname{rank}_{\mathrm{psd}} M \le
\operatorname{rank}_{\mathrm{SDP}} M + 1$.
```

The shift is one more diagonal block of size one, $\mu_i$ in $A_i$ and $1$ in $B_j$.

```{prf:proposition} Semidefinite and linear ranks
:label: prop-extended-formulations-core-semidefinite-le-linear
:nonumber:

$\operatorname{rank}_{\mathrm{psd}} M \le \operatorname{rank}_+ M$ and
$\operatorname{rank}_{\mathrm{SDP}} M \le \operatorname{rank}_{\mathrm{LP}} M$.
```

A nonnegative factorization $M = TU$ is the PSD factorization by the diagonal matrices of the
rows of $T$ and of the columns of $U$.

```{prf:proposition} Submatrices of the semidefinite ranks
:label: prop-extended-formulations-core-psd-submatrix
:nonumber:

Selecting rows and columns of $M$ increases neither $\operatorname{rank}_{\mathrm{psd}}$ nor
$\operatorname{rank}_{\mathrm{SDP}}$.
```

```{prf:lemma} Absorbing the shift, semidefinite case
:label: lem-extended-formulations-core-absorb-sdp
:nonumber:

Let $M_{ij} = \operatorname{tr}(A_i B_j) + \mu_i$ be an SDP factorization. Suppose that two rows
$i_1$, $i_2$ of $M$ have a zero entry each and that $M_{i_1 j} + M_{i_2 j} = c \gt 0$ for all
$j$. Then the matrices $A_i + (\mu_i / c)(A_{i_1} + A_{i_2})$ and $B_j$ form a PSD factorization
of $M$ of the same size.
```

```{prf:proposition} Rows with a constant sum, semidefinite case
:label: prop-extended-formulations-core-rows-constant-sum-sdp
:nonumber:

If two rows of $M$ add up to a constant and one of them is not constant, then
$\operatorname{rank}_{\mathrm{SDP}} M = \operatorname{rank}_{\mathrm{psd}} M$.
```

The argument is that of [](#prop-extended-formulations-core-rows-constant-sum), with
$\operatorname{tr}((A_{i_1} + A_{i_2}) B_j) = c - \mu_{i_1} - \mu_{i_2}$ for all $j$.

```{prf:proposition} Transposition and the PSD rank
:label: prop-extended-formulations-core-psd-transpose
:nonumber:

$\operatorname{rank}_{\mathrm{psd}} M^\top = \operatorname{rank}_{\mathrm{psd}} M$.
```

```{prf:proposition} Sums and the semidefinite ranks
:label: prop-extended-formulations-core-psd-add
:nonumber:

$\operatorname{rank}_{\mathrm{psd}}$ and $\operatorname{rank}_{\mathrm{SDP}}$ are subadditive.
```

```{prf:proposition} Products and the PSD rank
:label: prop-extended-formulations-core-psd-mul
:nonumber:

For entrywise nonnegative matrices $R$ and $C$,
$\operatorname{rank}_{\mathrm{psd}} (RM) \le \operatorname{rank}_{\mathrm{psd}} M$ and
$\operatorname{rank}_{\mathrm{psd}} (MC) \le \operatorname{rank}_{\mathrm{psd}} M$.
```

```{prf:proposition} Products and the SDP rank
:label: prop-extended-formulations-core-sdp-mul
:nonumber:

For entrywise nonnegative matrices $R$ and $C$,
$\operatorname{rank}_{\mathrm{SDP}} (RM) \le \operatorname{rank}_{\mathrm{SDP}} M$, and
$\operatorname{rank}_{\mathrm{SDP}} (MC) \le \operatorname{rank}_{\mathrm{SDP}} M$ if every column
of $C$ sums to one.
```

```{prf:proposition} Kronecker products and the PSD rank
:label: prop-extended-formulations-core-psd-kronecker
:nonumber:

$\operatorname{rank}_{\mathrm{psd}} (M \otimes N) \le \operatorname{rank}_{\mathrm{psd}} M \cdot
\operatorname{rank}_{\mathrm{psd}} N$.
```

```{prf:proposition} Hadamard products and the PSD rank
:label: prop-extended-formulations-core-psd-hadamard
:nonumber:

$\operatorname{rank}_{\mathrm{psd}} (M \circ N) \le \operatorname{rank}_{\mathrm{psd}} M \cdot
\operatorname{rank}_{\mathrm{psd}} N$.
```

Both products use the Kronecker products of the matrices of the two factorizations, and
$\operatorname{tr}\bigl((A \otimes A')(B \otimes B')\bigr) = \operatorname{tr}(AB)
\operatorname{tr}(A'B')$.

```{prf:proposition} Rank and PSD rank
:label: prop-extended-formulations-core-rank-le-psd-rank
:nonumber:

If $\operatorname{rank}_{\mathrm{psd}} M \le r$ for a matrix $M$ with finitely many columns, then
$\operatorname{rank} M \le \binom{r+1}{2}$.
```

The entries $\operatorname{tr}(A_i B_j)$ are inner products of symmetric matrices of size $r$,
which form a space of dimension $\binom{r+1}{2}$ [@gouveia2013lifts]. So the PSD rank is at
least of the order of the square root of the rank.

## SDP formulations of a matrix

```{prf:definition} SDP formulation of a matrix
:label: def-extended-formulations-core-sdp-formulation
:nonumber:

An *SDP formulation* of a matrix $M$ consists of a spectrahedron, a point $p_j$ of the
spectrahedron for every column $j$, and an affine function $w_i$ for every row $i$ that is
nonnegative on the spectrahedron, such that $w_i(p_j) = M_{ij}$. Its *size* is the size of the
spectrahedron.
```

```{prf:theorem} From an SDP formulation to a factorization
:label: thm-extended-formulations-core-sdp-formulation-factorization
:nonumber:

Let $M$ have an SDP formulation with spectrahedron $\{x \in L : G(x) \succeq 0\}$ and points
$p_j$. Then $M_{ij} = \operatorname{tr}(A_i B_j) + \mu_i$ is an SDP factorization for
$B_j = G(p_j)$ and some $A$ and $\mu$.
```

By Farkas' lemma for spectrahedra, $w_i = \operatorname{tr}(A_i\, G(\cdot)) + \mu_i$ on the
spectrahedron. No strictly feasible point is needed: the argument that a slice without interior
point lies in a smaller cone [@braun2014affine] is the facial reduction inside that lemma.

```{prf:theorem} From an SDP factorization to a formulation
:label: thm-extended-formulations-core-sdp-factorization-formulation
:nonumber:

Let $M_{ij} = \operatorname{tr}(A_i B_j) + \mu_i$ be an SDP factorization. The cone of positive
semidefinite matrices, the matrices $B_j$ as points and the functions
$w_i(X) = \operatorname{tr}(A_i X) + \mu_i$ form an SDP formulation of $M$.
```

```{prf:theorem} Formulation complexity, semidefinite case
:label: thm-extended-formulations-core-sdp-formulation-complexity
:nonumber:

$\operatorname{rank}_{\mathrm{SDP}} M \le r$ if and only if $M$ has an SDP formulation of size
$r$ in some $\mathbb{R}^d$.
```

This is the matrix form of the semidefinite half of the factorization theorem of
@braun2014affine [Theorem 3.5].

## PSD extensions

```{prf:definition} PSD extension
:label: def-extended-formulations-core-psd-extension
:nonumber:

A *PSD extension* of a set $S$ is a spectrahedron together with an affine map whose image of the
spectrahedron is $S$. Its *size* is the size of the spectrahedron.
```

```{prf:definition} Sets with a PSD extension of size r
:label: def-extended-formulations-core-has-psd-extension
:nonumber:

A set $S$ *has a PSD extension of size $r$* if it has a PSD extension by $r \times r$ matrices
whose spectrahedron lies in some $\mathbb{R}^d$.
```

```{prf:definition} Semidefinite extension complexity
:label: def-extended-formulations-core-xc-psd
:nonumber:

The *semidefinite extension complexity* $\operatorname{xc}_{\mathrm{SDP}}(S)$ is the least $r$
such that $S$ has a PSD extension of size $r$.
```

```{prf:definition} Semidefinite extension complexity of a pair
:label: def-extended-formulations-core-xc-psd-pair
:nonumber:

For sets $S \subseteq Q$, $\operatorname{xc}_{\mathrm{SDP}}(S, Q)$ is the least
$\operatorname{xc}_{\mathrm{SDP}}(K)$ over all sets $K$ with $S \subseteq K \subseteq Q$.
```

```{prf:proposition} The semidefinite extension complexity through extensions
:label: prop-extended-formulations-core-xc-psd-spec
:nonumber:

$\operatorname{xc}_{\mathrm{SDP}}(S) \le r$ if and only if $S$ has a PSD extension of size $r$. A
PSD extension of $S$ whose spectrahedron lies in a finite-dimensional space, by matrices indexed
by $K$, gives $\operatorname{xc}_{\mathrm{SDP}}(S) \le |K|$.
```

```{prf:proposition} Linear and semidefinite extensions
:label: prop-extended-formulations-core-xc-psd-le-xc
:nonumber:

$\operatorname{xc}_{\mathrm{SDP}}(S) \le \operatorname{xc}(S)$.
```

A polyhedron $\{x \in L : s_k(x) \ge 0\}$ is the spectrahedron of the diagonal matrices with
entries $s_k(x)$.

```{prf:theorem} From a PSD extension to a factorization
:label: thm-extended-formulations-core-psd-extension-factorization
:nonumber:

Let the set $K$ have a PSD extension by matrices indexed by a finite set $R$. If $K$ contains the
points $v_j$ and the affine functions $h_i$ are nonnegative on $K$, then the slack matrix
$(h_i(v_j))$ has an SDP factorization by matrices indexed by $R$.
```

```{prf:definition} The semidefinite relaxation of a factorization
:label: def-extended-formulations-core-psd-relaxation
:nonumber:

For affine functions $h_i$, matrices $A_i$ indexed by a finite set and a vector $\mu$, the
*semidefinite relaxation* is the set of all $x$ such that some positive semidefinite $Y$
satisfies $h_i(x) = \operatorname{tr}(A_i Y) + \mu_i$ for all $i$.
```

```{prf:theorem} From a factorization to a PSD extension
:label: thm-extended-formulations-core-psd-factorization-extension
:nonumber:

Let $(A, B, \mu)$ be an SDP factorization, by matrices indexed by $K$, of the slack matrix of
points $v_j$ and affine functions $h_i$ in a finite-dimensional space. The semidefinite
relaxation of $h$, $A$ and $\mu$ contains all $v_j$, all $h_i$ are nonnegative on it, and it has
a PSD extension of size $|K|$.
```

```{prf:theorem} The factorization theorem for pairs, semidefinite case
:label: thm-extended-formulations-core-psd-sandwich
:nonumber:

For points $v_j$ and affine functions $h_i$ in a finite-dimensional real vector space, with
$P = \operatorname{conv}\{v_j\}$ and $Q = \{x : h_i(x) \ge 0 \text{ for all } i\}$,

$$
\operatorname{xc}_{\mathrm{SDP}}(P, Q) = \operatorname{rank}_{\mathrm{SDP}} \bigl(h_i(v_j)\bigr) .
$$
```

```{prf:theorem} The lower bound from a slack matrix, with the SDP rank
:label: thm-extended-formulations-core-psd-slack-lower-bound-sdp
:nonumber:

If the set $K$ contains the points $v_j$ and the affine functions $h_i$ are nonnegative on $K$,
then $\operatorname{rank}_{\mathrm{SDP}} \bigl(h_i(v_j)\bigr) \le
\operatorname{xc}_{\mathrm{SDP}}(K)$.
```

```{prf:theorem} The lower bound from a slack matrix, semidefinite case
:label: thm-extended-formulations-core-psd-slack-lower-bound
:nonumber:

Let $v_1, \dots, v_n$ be points, two of them distinct, and let the affine functions $h_i$ be
nonnegative at these points. Then

$$
\operatorname{rank}_{\mathrm{psd}} \bigl(h_i(v_j)\bigr)
\le \operatorname{xc}_{\mathrm{SDP}}(\operatorname{conv}\{v_1, \dots, v_n\}) .
$$
```

```{prf:theorem} Yannakakis' theorem, semidefinite case with the SDP rank
:label: thm-extended-formulations-core-yannakakis-sdp
:nonumber:

If $P = \operatorname{conv}\{v_j\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ in a
finite-dimensional real vector space, then
$\operatorname{xc}_{\mathrm{SDP}}(P) = \operatorname{rank}_{\mathrm{SDP}} \bigl(h_i(v_j)\bigr)$.
```

```{prf:theorem} Yannakakis' theorem, semidefinite case
:label: thm-extended-formulations-core-yannakakis-psd
:nonumber:

Let $P = \operatorname{conv}\{v_1, \dots, v_n\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ in a
finite-dimensional real vector space, with two of the points distinct. Then

$$
\operatorname{xc}_{\mathrm{SDP}}(P) = \operatorname{rank}_{\mathrm{psd}} \bigl(h_i(v_j)\bigr) .
$$
```

This is the theorem of @gouveia2013lifts for the positive semidefinite cone, in the form of
@fiorini2015exponential [Theorem 13]. The proofs are those of the linear case, with Farkas' lemma
for spectrahedra in place of the affine form of Farkas' lemma, and the shift is absorbed in the
same way.

```{prf:proposition} Affine images, semidefinite case
:label: prop-extended-formulations-core-xc-psd-image
:nonumber:

$\operatorname{xc}_{\mathrm{SDP}}(g(S)) \le \operatorname{xc}_{\mathrm{SDP}}(S)$ for every affine
map $g$.
```

```{prf:proposition} Slices, semidefinite case
:label: prop-extended-formulations-core-xc-psd-slice
:nonumber:

$\operatorname{xc}_{\mathrm{SDP}}(S \cap A) \le \operatorname{xc}_{\mathrm{SDP}}(S)$ for every
affine subspace $A$.
```

```{prf:proposition} Products, semidefinite case
:label: prop-extended-formulations-core-xc-psd-product
:nonumber:

$\operatorname{xc}_{\mathrm{SDP}}(S \times S') \le \operatorname{xc}_{\mathrm{SDP}}(S) +
\operatorname{xc}_{\mathrm{SDP}}(S')$.
```

```{prf:proposition} Intersections, semidefinite case
:label: prop-extended-formulations-core-xc-psd-intersection
:nonumber:

$\operatorname{xc}_{\mathrm{SDP}}(S \cap S') \le \operatorname{xc}_{\mathrm{SDP}}(S) +
\operatorname{xc}_{\mathrm{SDP}}(S')$ for sets $S$ and $S'$ in the same space.
```

The product of two spectrahedra is the spectrahedron of the block diagonal matrices.

## Entrywise squares

```{prf:theorem} Entrywise squares
:label: thm-extended-formulations-core-psd-rank-square
:nonumber:

Let $M$ be a real matrix with $M_{ij} = (t_i^\top u_j)^2$ for vectors $t_i, u_j \in \mathbb{R}^r$.
Then $\operatorname{rank}_{\mathrm{psd}}(M) \le r$.
```

The matrices $T_i = t_i t_i^\top$ and $U_j = u_j u_j^\top$ are positive semidefinite, and
$\operatorname{tr}(T_i U_j) = (t_i^\top u_j)^2$. This is the factorization in the proof of
@fiorini2015exponential [Theorem 16].

```{prf:corollary} Entrywise squares of a matrix of low rank
:label: cor-extended-formulations-core-psd-rank-square-rank
:nonumber:

Let $M$ and $N$ be real matrices with finitely many columns and $M_{ij} = N_{ij}^2$ for all $i$
and $j$. Then $\operatorname{rank}_{\mathrm{psd}}(M) \le \operatorname{rank}(N)$.
```

A matrix of rank $r$ is a product of two matrices with $r$ columns and $r$ rows.

```{prf:corollary} Polytopes with a 0/1 slack matrix
:label: cor-extended-formulations-core-xc-psd-zero-one
:nonumber:

Let $P = \operatorname{conv}\{v_j\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ for points $v_j$
and affine functions $h_i$ on a finite-dimensional space, and suppose that every slack
$h_i(v_j)$ is $0$ or $1$. Then $\operatorname{xc}_{\mathrm{SDP}}(P) \le \dim(P) + 1$.
```

A 0/1 matrix is its own entrywise square. With a base point $v_0$ among the $v_j$, the slack is
$h_i(v_j) = h_i(v_0) + \ell_i(v_j - v_0)$ for the linear part $\ell_i$ of $h_i$, and the
differences $v_j - v_0$ span a space of dimension $\dim(P)$. So the slack matrix has a
factorization of size $\dim(P) + 1$ [@fiorini2015exponential, Corollary 17].

## Unique disjointness, the correlation polytope and the cut polytope

Most lower bounds on the size of extended formulations start from one matrix and one polytope.
Fix a set of $n$ elements, say $[n] = \{1, \dots, n\}$. A subset $a \subseteq [n]$ stands for its
indicator vector in $\{0, 1\}^n$, so that $a^\top b = |a \cap b|$ for two subsets $a$ and $b$.

```{prf:definition} The matrix of unique disjointness
:label: def-extended-formulations-core-udisj
:nonumber:

The rows and the columns of the matrix $M = M(n)$ are indexed by the subsets of $[n]$, and

$$
M_{ab} = (1 - |a \cap b|)^2 = (1 - a^\top b)^2 .
$$
```

```{prf:proposition} The entries of the matrix
:label: prop-extended-formulations-core-udisj-entries
:nonumber:

The entries of $M$ are nonnegative, $M_{ab} = 1$ if $a$ and $b$ are disjoint, and $M_{ab} = 0$
if and only if $a$ and $b$ have exactly one common element.
```

The unique disjointness problem is to tell disjoint sets from sets with exactly one common
element. A matrix with the entry $1$ at the disjoint pairs and $0$ at the pairs with one common
element is a unique disjointness matrix; its other entries are not prescribed. The matrix $M$ is
the one of @fiorini2015exponential.

```{prf:lemma} Sets of disjoint pairs
:label: lem-extended-formulations-core-disjoint-pairs
:nonumber:

Let $R$ be a set of pairs $(a, b)$ of disjoint subsets of $[n]$ such that $|a \cap b'| \neq 1$
for all $(a, b)$ and $(a', b')$ in $R$. Then $|R| \le 2^n$.
```

This is the heart of the proof of @kaibel2015short [Theorem 1], by induction on $n$. Let $R_1$
consist of the pairs $(a, b) \in R$ with $n \notin b$ such that $n \in a$ or
$(a \cup \{n\}, b) \notin R$, and define $R_2$ in the same way with the roles of $a$ and $b$
exchanged. Removing the element $n$ from both sets of a pair is injective on $R_1$ and on $R_2$,
and the images satisfy the hypothesis for $[n - 1]$, so $|R_1| + |R_2| \le 2 \cdot 2^{n-1}$. Every
pair of $R$ lies in $R_1$ or in $R_2$: this is clear if $n \in a \cup b$, and otherwise
$(a \cup \{n\}, b)$ and $(a, b \cup \{n\})$ cannot both lie in $R$, because
$(a \cup \{n\}) \cap (b \cup \{n\}) = \{n\}$.

```{prf:proposition} Disjoint pairs and rectangles
:label: prop-extended-formulations-core-disjoint-pairs-count
:nonumber:

There are $3^n$ pairs of disjoint subsets of $[n]$, and a rectangle inside the support of $M$
contains at most $2^n$ of them.
```

A rectangle inside the support contains no pair of sets with exactly one common element, so the
disjoint pairs in it satisfy the hypothesis of the lemma.

```{prf:theorem} The nonnegative rank of unique disjointness
:label: thm-extended-formulations-core-udisj-rank
:nonumber:

Every cover of the support of $M(n)$ by rectangles inside the support has at least $(3/2)^n$
rectangles. In particular $\operatorname{rank}_+ M(n) \ge (3/2)^n$.
```

The weighted covering bound, with weight one on the $3^n$ pairs of disjoint sets, gives
$3^n \le r \cdot 2^n$ for a cover by $r$ rectangles. This is Theorem 1 of
@fiorini2015exponential with the constant of @kaibel2015short. Bounds for the shifts
$M + (\rho - 1)$ and for all unique disjointness matrices are in the entries
[Common information and unique disjointness](../common-information-unique-disjointness/index.md)
and
[Information-theoretic approximations of the nonnegative rank](../information-theoretic-nonnegative-rank/index.md).

```{prf:proposition} The PSD rank of unique disjointness
:label: prop-extended-formulations-core-udisj-psd-rank
:nonumber:

$M_{ab}$ is the square of the product of the vectors $(1, -a)$ and $(1, b)$ of length $n + 1$.
Hence $\operatorname{rank}_{\mathrm{psd}}(M(n)) \le n + 1$.
```

So the matrix separates the nonnegative rank from the PSD rank
[@fiorini2015exponential, Corollary 19].

```{prf:definition} The matrices $b b^\top$
:label: def-extended-formulations-core-cor-point
:nonumber:

For $b \subseteq [n]$, the matrix $b b^\top \in \mathbb{R}^{n \times n}$ has the entry $1$ at
$(i, j)$ if $i$ and $j$ both lie in $b$, and $0$ otherwise.
```

```{prf:definition} The correlation polytope
:label: def-extended-formulations-core-cor
:nonumber:

The *correlation polytope* is the convex hull of these $2^n$ matrices,

$$
\operatorname{COR}(n) = \operatorname{conv}\{b b^\top : b \in \{0, 1\}^n\}
  \subseteq \mathbb{R}^{n \times n} .
$$
```

```{prf:definition} The relaxation of the correlation polytope
:label: def-extended-formulations-core-cor-relaxation
:nonumber:

The polyhedron $Q(n)$ consists of the matrices $x \in \mathbb{R}^{n \times n}$ with

$$
\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle
  = 2 \sum_{i \in a} x_{ii} - \sum_{i, j \in a} x_{ij} \le 1
  \qquad \text{for all } a \subseteq [n] .
$$
```

```{prf:lemma} The slack of a vertex
:label: lem-extended-formulations-core-cor-slack
:nonumber:

For all $a, b \subseteq [n]$, the slack of the vertex $b b^\top$ in the inequality of $a$ is

$$
1 - \langle 2 \operatorname{diag}(a) - a a^\top, b b^\top \rangle = M_{ab} .
$$

In particular $\operatorname{COR}(n) \subseteq Q(n)$.
```

Indeed $\langle \operatorname{diag}(a), b b^\top \rangle = |a \cap b|$ and
$\langle a a^\top, b b^\top \rangle = |a \cap b|^2$ [@fiorini2015exponential, Lemma 6].

```{prf:theorem} The correlation polytope
:label: thm-extended-formulations-core-xc-cor
:nonumber:

For every $n \ge 1$,

$$
(3/2)^n \le \operatorname{xc}(\operatorname{COR}(n)) \le 2^n .
$$
```

The lower bound is the lower bound from a slack matrix; the inequalities need not describe the
polytope. The upper bound holds because the polytope has $2^n$ vertices. For $n = 0$ the polytope
is a single point and its extension complexity is $0$.

```{prf:theorem} Between the correlation polytope and its relaxation
:label: thm-extended-formulations-core-cor-sandwich
:nonumber:

Every set $K$ with $\operatorname{COR}(n) \subseteq K \subseteq Q(n)$ has
$\operatorname{xc}(K) \ge (3/2)^n - 1$, and some such set has
$\operatorname{xc}_{\mathrm{SDP}}(K) \le n + 1$.
```

By the factorization theorem for pairs, the least extension complexity of a set between
$\operatorname{COR}(n)$ and $Q(n)$ is the LP rank of $M$, which is at least the nonnegative rank
minus one, and the least semidefinite extension complexity is the SDP rank of $M$, which is at
most the PSD rank.

```{prf:proposition} Dilates of the relaxation
:label: prop-extended-formulations-core-cor-dilate
:nonumber:

Let $\rho \gt 0$. The dilate $\rho\, Q(n)$ is the set of the matrices $x$ with
$\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle \le \rho$ for all $a \subseteq [n]$, the
slack of the vertex $b b^\top$ in the inequality of $a$ is $M_{ab} + \rho - 1$, and the least
extension complexity of a set between $\operatorname{COR}(n)$ and $\rho\, Q(n)$ is the LP rank of
the matrix $M + (\rho - 1)$.
```

For $\rho \ge 1$ a set between $\operatorname{COR}(n)$ and $\rho\, Q(n)$ is a polyhedral
approximation of the correlation polytope within the factor $\rho$ for the objective functions of
the inequalities; this is the setting of Braun, Fiorini, Pokutta and Steurer
[@braun2015approximation].

```{prf:definition} Cut vectors
:label: def-extended-formulations-core-cut-vector
:nonumber:

Let $V$ be the vertex set of a complete graph; its edges are the unordered pairs of distinct
vertices. The *cut vector* $\chi^{\delta(X)}$ of a set $X \subseteq V$ is the function on the
edges that is $1$ on the edges with exactly one end in $X$ and $0$ on all others.
```

```{prf:definition} The cut polytope
:label: def-extended-formulations-core-cut
:nonumber:

The *cut polytope* $\operatorname{CUT}(V)$ is the convex hull of the cut vectors of all
$X \subseteq V$. For $|V| = n$ it is written $\operatorname{CUT}(n)$.
```

```{prf:theorem} Cut and correlation polytopes
:label: thm-extended-formulations-core-cut-correlation
:nonumber:

Let the complete graph have the vertices $0, 1, \dots, n$. There are linear maps $f$ from the
space of $\operatorname{CUT}(n + 1)$ to $\mathbb{R}^{n \times n}$ and $g$ in the other direction
with $g \circ f = \mathrm{id}$ and

$$
f(\operatorname{CUT}(n + 1)) = \operatorname{COR}(n), \qquad
g(\operatorname{COR}(n)) = \operatorname{CUT}(n + 1) .
$$
```

This is the theorem of @desimone1990cut, by the covariance map

$$
f(x)_{ii} = x_{0i}, \qquad f(x)_{ij} = \tfrac{1}{2}\,(x_{0i} + x_{0j} - x_{ij}) \quad (i \neq j),
$$

with $g(y)_{0i} = y_{ii}$ and $g(y)_{ij} = y_{ii} + y_{jj} - y_{ij} - y_{ji}$. A cut does not
change when $X$ is replaced by its complement, so let $b$ be the side of the cut that does not
contain the vertex $0$. Then $x_{0i} = b_i$ and $x_{ij} = b_i + b_j - 2 b_i b_j$, so $f$ maps the
cut vector to $b b^\top$, and $g$ maps $b b^\top$ back.

```{prf:proposition} Cut polytopes of smaller graphs
:label: prop-extended-formulations-core-cut-mono
:nonumber:

Let $V$ embed into $W$. Restricting a function on the edges of $W$ to the edges inside $V$ is a
linear map of $\operatorname{CUT}(W)$ onto $\operatorname{CUT}(V)$. In particular
$\operatorname{xc}(\operatorname{CUT}(V)) \le \operatorname{xc}(\operatorname{CUT}(W))$.
```

The restriction maps the cut vector of $Y \subseteq W$ to the cut vector of $Y \cap V$.

```{prf:theorem} The cut polytope
:label: thm-extended-formulations-core-xc-cut
:nonumber:

For every $n$,
$\operatorname{xc}(\operatorname{CUT}(n + 1)) = \operatorname{xc}(\operatorname{COR}(n))$, and for
every $n \ge 2$,

$$
\operatorname{xc}(\operatorname{CUT}(n)) \ge (3/2)^{n-1} .
$$
```

This is Theorem 7 of @fiorini2015exponential with the constant of @kaibel2015short. The entry
[Exponential lower bounds for polytopes in combinatorial optimization](../exponential-lower-bounds-polytopes/index.md)
carries the bound on to stable set polytopes and to the traveling salesman polytope.

## Perfect matchings

The second family of lower bounds is about matchings. Several entries state their results for
perfect matchings of a complete graph and for the edges of a matching inside a set of vertices.

```{prf:definition} Perfect matchings
:label: def-extended-formulations-core-perfect-matching
:nonumber:

A *perfect matching* of the complete graph on a set $V$ of vertices is given by the map
$\mu \colon V \to V$ that sends every vertex to its partner. These maps are the involutions
without fixed points: $\mu(\mu(v)) = v$ and $\mu(v) \ne v$ for all $v$. The edges of the
matching are the pairs $\{v, \mu(v)\}$.
```

```{prf:proposition} Perfect matchings exist
:label: prop-extended-formulations-core-perfect-matching-exists
:nonumber:

A finite set with an even number of elements has a perfect matching.
```

```{prf:definition} Crossing edges
:label: def-extended-formulations-core-crossing
:nonumber:

For a set $U \subseteq V$, the number $|\delta(U) \cap M|$ of edges of the matching $M$ with
exactly one endpoint in $U$ is the number of vertices $v \in U$ with $\mu(v) \notin U$.
```

```{prf:definition} Edges inside a set
:label: def-extended-formulations-core-inside-edges
:nonumber:

The number $|E[U] \cap M|$ of edges of $M$ with both endpoints in $U$ is half the number of
vertices $v \in U$ with $\mu(v) \in U$.
```

```{prf:lemma} Parity of the crossing edges
:label: lem-extended-formulations-core-crossing-parity
:nonumber:

Let $M$ be a perfect matching and $U$ a set of vertices. Then $|\delta(U) \cap M|$ is odd if and
only if $|U|$ is odd. In particular a set of odd size is crossed by at least one edge.
```

The vertices of $U$ whose partner lies in $U$ come in pairs.

```{prf:lemma} The edges inside a set
:label: lem-extended-formulations-core-inside-edges-spec
:nonumber:

$|E[U] \cap M| = \tfrac{1}{2}\bigl(|U| - |\delta(U) \cap M|\bigr)$ for every matching $M$ and
every set $U$. Hence a perfect matching has at most $(|U| - 1)/2$ edges inside a set $U$ of odd
size.
```

These are the odd set inequalities of Edmonds: the objective function of the complete graph on
an odd set $U$ has the value $|E[U] \cap M|$, at most $(|U| - 1)/2$, and its slack
$\tfrac{1}{2}(|\delta(U) \cap M| - 1)$ depends on the crossing edges only.

```{prf:definition} The slack matrix of the matching problem
:label: def-extended-formulations-core-matching-slack
:nonumber:

For a real number $\varepsilon$, the matrix $S^{+\varepsilon}$ has a row for every perfect
matching $M$ of the complete graph on $V$, a column for every set $U \subseteq V$ of odd size,
and the entries $\tfrac{1}{2}\bigl(|\delta(U) \cap M| - 1 + \varepsilon\bigr)$.
```

```{prf:definition} The matching problem on odd sets
:label: def-extended-formulations-core-fc-matching-odd-sets
:nonumber:

The approximation problem $\mathrm{Matching}^*_\varepsilon$ has the perfect matchings of the
complete graph on $V$ as feasible solutions and an objective function
$f_U(M) = |E[U] \cap M|$ for every set $U$ of odd size, with the completeness guarantee
$(|U| - 1 + \varepsilon)/2$ and the soundness guarantee $(|U| - 1)/2$. Its
[formulation complexity](#def-extended-formulations-core-fc-lp) is denoted by
$\operatorname{fc}(\mathrm{Matching}^*_\varepsilon)$.
```

```{prf:proposition} The slack matrix of the matching problem
:label: prop-extended-formulations-core-matching-problem-slack
:nonumber:

The slack of the objective function of an odd set $U$ at a perfect matching $M$ is the entry
$S^{+\varepsilon}_{M, U}$, and

$$
\operatorname{rank}_+ S^{+\varepsilon} \le \operatorname{fc}(\mathrm{Matching}^*_\varepsilon) + 1 .
$$
```

The slack matrix of the problem is the transpose of $S^{+\varepsilon}$, its LP rank is the
formulation complexity by the
[factorization theorem](#thm-extended-formulations-core-problem-factorization), and the
nonnegative rank is at most the LP rank plus one. The entry
[The matching polytope does not admit fully-polynomial size relaxation schemes](../matching-relaxation-schemes/index.md)
bounds the nonnegative rank of $S^{+\varepsilon}$ from below, and the entries on
[strong reductions](../strong-reductions-extended-formulations/index.md),
[LP hardness in P](../lp-hardness-in-p/index.md) and
[symmetric semidefinite programs for matching](../matching-symmetric-sdp/index.md) use the
problem or the matrix.

Some arguments remove vertices. For them the perfect matchings of all subsets of the vertices
are maps on the same set.

```{prf:definition} Perfect matchings of a set of vertices
:label: def-extended-formulations-core-perfect-matching-on
:nonumber:

A *perfect matching of the complete graph on a set $S$* of vertices is, as a map on all
vertices, an involution that maps $S$ to itself without fixed points and fixes the vertices
outside $S$.
```

```{prf:proposition} Perfect matchings of all vertices
:label: prop-extended-formulations-core-perfect-matching-on-univ
:nonumber:

The perfect matchings of the set of all vertices are the perfect matchings of the complete
graph.
```

```{prf:proposition} Perfect matchings of a set: existence, a new edge, parity
:label: prop-extended-formulations-core-perfect-matching-on-spec
:nonumber:

A set $S$ with an even number of vertices has a perfect matching. A perfect matching of $S$ and
two further vertices $a \ne b$ form a perfect matching of $S \cup \{a, b\}$ in which $a$ and $b$
are partners. A perfect matching of $S$ crosses a subset $U \subseteq S$ an odd number of times
if and only if $|U|$ is odd.
```

```{prf:proposition} Relabelling
:label: prop-extended-formulations-core-matching-relabel
:nonumber:

Let $e \colon V \to W$ be a bijection and $\mu$ a perfect matching of the complete graph on $V$.
Then $e \circ \mu \circ e^{-1}$ is a perfect matching of the complete graph on $W$, and it
crosses $e(U)$ as often as $\mu$ crosses $U$.
```

In particular the permutations of $V$ act on the perfect matchings by conjugation.

## Vertex covers and independent sets

The feasible solutions of two more problems that several entries share.

```{prf:definition} Vertex covers
:label: def-extended-formulations-core-vertex-cover
:nonumber:

A *vertex cover* of a graph $G$ is a set of vertices that contains an endpoint of every edge.
```

```{prf:definition} Independent sets
:label: def-extended-formulations-core-independent-set
:nonumber:

An *independent set* of a graph $G$ is a set of vertices that contains no edge.
```

```{prf:proposition} Covers and independent sets
:label: prop-extended-formulations-core-vertex-cover-compl
:nonumber:

A set of vertices of a finite graph is a vertex cover if and only if its complement is an
independent set.
```

Both sets are the feasible solutions of an optimization problem on a fixed graph $G$, in the
sense of the [section on problems](#def-extended-formulations-core-fc-lp) below, with one
instance for every set $W$ of vertices, which stands for the induced subgraph on $W$.

```{prf:definition} The optimum of a vertex cover instance
:label: def-extended-formulations-core-vertex-cover-opt
:nonumber:

For a set $W$ of vertices, the cost of a vertex cover $U$ of $G$ is $|U \cap W|$, and
$\mathrm{OPT}(W)$ is the infimum of the costs of the vertex covers of $G$.
```

```{prf:definition} The vertex cover problem
:label: def-extended-formulations-core-fc-vertex-cover
:nonumber:

The problem $\mathrm{VertexCover}(G)$ has the vertex covers of $G$ as feasible solutions and an
instance for every set $W$ of vertices, with the cost $|U \cap W|$. Its formulation complexity
$\operatorname{fc}_+(\mathrm{VertexCover}(G), \rho)$ is the least size of a linear programming
relaxation with $\mathrm{LP}(W) \ge \mathrm{OPT}(W) / \rho$ for all $W$.
```

```{prf:definition} The optimum of an independent set instance
:label: def-extended-formulations-core-independent-set-opt
:nonumber:

For a set $W$ of vertices, the value of an independent set $I$ of $G$ is $|I \cap W|$, and
$\mathrm{OPT}(W)$ is the supremum of the values of the independent sets of $G$.
```

```{prf:definition} The independent set problem
:label: def-extended-formulations-core-fc-independent-set
:nonumber:

The problem $\mathrm{IndependentSet}(G)$ has the independent sets of $G$ as feasible solutions
and an instance for every set $W$ of vertices, with the value $|I \cap W|$. Its formulation
complexity $\operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho)$ is the least size of a
linear programming relaxation with $\mathrm{LP}(W) \le \rho\, \mathrm{OPT}(W)$ for all $W$.
```

For $\rho = 1$ the independent set problem is the stable set problem of $G$ with the objective
functions of the induced subgraphs, and every extended formulation of the stable set polytope of
$G$ is a formulation of it.

```{prf:proposition} The optima are attained
:label: prop-extended-formulations-core-graph-optimum-spec
:nonumber:

Let $G$ be a graph on finitely many vertices and $W$ a set of vertices. Then some vertex cover
$U$ has $|U \cap W|$ equal to the optimum of the vertex cover instance, and no vertex cover has
less; and some independent set $I$ has $|I \cap W|$ equal to the optimum of the independent set
instance, and no independent set has more.
```

```{prf:proposition} Larger factors are easier
:label: prop-extended-formulations-core-graph-factor-monotone
:nonumber:

For $\rho \le \rho'$, the formulation complexity of the independent set problem for $\rho'$ is
at most that for $\rho$, and the same holds for vertex cover if $\rho \gt 0$.
```

The entries
[No small linear program approximates vertex cover within a factor 2 − ε](../vertex-cover-linear-programs/index.md)
and [Affine reductions for LPs and SDPs](../affine-reductions-lp-sdp/index.md) state their
results for these problems and for variants of them.

## Incidence vectors and the spanning tree polytope

Several entries work in the *edge space* of the complete graph on a set $V$ of vertices: the
real vectors indexed by the unordered pairs of vertices. In Lean the pairs $\{a, a\}$ are
indices too, and all vectors that occur vanish there.

```{prf:definition} Incidence vector
:label: def-extended-formulations-core-graph-incidence
:nonumber:

The *incidence vector* $\chi_G$ of a graph $G$ on $V$ has the entry $1$ at the edges of $G$ and
the entry $0$ at all other unordered pairs of vertices.
```

```{prf:proposition} The incidence vector
:label: prop-extended-formulations-core-graph-incidence-spec
:nonumber:

$\chi_G(\{a, b\}) = 1$ if $a$ and $b$ are adjacent in $G$, and $\chi_G(\{a, b\}) = 0$
otherwise; in particular $\chi_G(\{a, a\}) = 0$.
```

```{prf:definition} Spanning tree polytope
:label: def-extended-formulations-core-spanning-tree-polytope
:nonumber:

The *spanning tree polytope* of the complete graph on $V$ is the convex hull of the incidence
vectors of the spanning trees, the connected graphs on $V$ without cycles.
```

```{prf:definition} The action on the edge space
:label: def-extended-formulations-core-edge-action
:nonumber:

The permutations of $V$ act on the edge space by affine maps: the permutation $g$ sends the
vector $x$ to the vector $g x$ with $(g x)_{\{a, b\}} = x_{\{g^{-1} a,\, g^{-1} b\}}$.
```

```{prf:proposition} The action on the edge space
:label: prop-extended-formulations-core-edge-action-spec
:nonumber:

$(g x)_{\{a, b\}} = x_{\{g^{-1} a,\, g^{-1} b\}}$ for every permutation $g$ of $V$, every
vector $x$ and all vertices $a$ and $b$.
```

```{prf:proposition} Relabelling
:label: prop-extended-formulations-core-graph-incidence-relabel
:nonumber:

For a permutation $g$ of $V$ and a graph $G$ on $V$, the graph $g(G)$ with the edges
$\{g(a), g(b)\}$ for the edges $\{a, b\}$ of $G$ has the incidence vector
$\chi_{g(G)} = g\, \chi_G$. The spanning tree polytope is invariant under the action on the
edge space.
```

The image of a spanning tree under a permutation of the vertices is a spanning tree. So the
spanning tree polytope with this action is a set with a group of affine symmetries, as in the
section on [symmetric formulations](#def-extended-formulations-core-symmetric-extension) below.

```{prf:lemma} Forests
:label: lem-extended-formulations-core-forest-edges-inside
:nonumber:

A forest has at most $|U| - 1$ edges inside a nonempty finite set $U$ of vertices:

$$
\sum_{e \subseteq U} \chi_G(e) \le |U| - 1
$$

for every graph $G$ without cycles, on any set of vertices.
```

The edges of $G$ inside $U$ form a forest on $U$. A forest on a nonempty finite set is contained
in a spanning tree of the complete graph on this set, and a tree on $m$ vertices has $m - 1$
edges.

```{prf:proposition} The subtour inequalities are valid
:label: prop-extended-formulations-core-subtour-inequalities
:nonumber:

Let $V$ be finite. Every point $x$ of the spanning tree polytope satisfies $x \ge 0$,
$x_{\{a, a\}} = 0$ for all vertices $a$,

$$
\sum_{e \subseteq U} x_e \le |U| - 1 \quad \text{for all nonempty } U \subseteq V,
\qquad \sum_{e} x_e = |V| - 1 .
$$
```

These conditions hold for the incidence vectors of spanning trees by the lemma, and they define
a convex set. By a theorem of Edmonds [@edmonds1971matroids] they describe the spanning tree
polytope; this converse is not part of this entry. The entries
[Symmetric formulations of the spanning-tree polytope](../spanning-tree-symmetric-ef/index.md)
and
[An algebraic approach to symmetric extended formulations](../algebraic-symmetric-extended-formulations/index.md)
prove lower bounds for symmetric formulations of this polytope, and
[Nonnegative rank of the spanning-tree slack matrix](../spanning-tree-min-split/index.md)
bounds the nonnegative rank of the slack matrix of the inequalities above.

## Optimization problems and reductions

A formulation need not start from a polytope. Following Braun, Pokutta and Zink
[@braun2014affine], an *optimization problem* is a function $\operatorname{val}_f(s)$ of an
instance $f$ and a feasible solution $s$, and approximation is expressed by two functions of the
instance: a formulation has to certify the *completeness guarantee* $C(f)$ for the instances
whose optimum is bounded by the *soundness guarantee* $S(f)$. A sign $\tau$ selects maximization
($\tau = 1$) or minimization ($\tau = -1$). Exact optimization of a maximization problem is the
case $C(f) = S(f) = \max_s \operatorname{val}_f(s)$.

```{prf:definition} Instances that satisfy the soundness guarantee
:label: def-extended-formulations-core-sound-instance
:nonumber:

An instance $f$ *satisfies the soundness guarantee* $S$ if
$\tau \operatorname{val}_f(s) \le \tau S(f)$ for all solutions $s$. For $\tau = 1$ its values are
at most $S(f)$, and for $\tau = -1$ they are at least $S(f)$.
```

```{prf:definition} Slack matrix of an optimization problem
:label: def-extended-formulations-core-problem-slack
:nonumber:

The *slack matrix* of the problem $\operatorname{val}$ with guarantees $C$ and $S$ has a row for
every instance $f$ that satisfies the soundness guarantee, a column for every solution $s$, and
the entries $\tau\,(C(f) - \operatorname{val}_f(s))$.
```

```{prf:definition} LP formulation of an optimization problem
:label: def-extended-formulations-core-problem-lp-formulation
:nonumber:

An *LP formulation* of the problem with guarantees $C$ and $S$ consists of a polyhedron, a point
$p_s$ of it for every solution $s$, and an affine function $w_f$ for every instance $f$ that
satisfies the soundness guarantee, such that $w_f(p_s) = \operatorname{val}_f(s)$ for all $s$
and $\tau\, w_f(x) \le \tau\, C(f)$ for all points $x$ of the polyhedron. Its *size* is the
number of inequalities of the polyhedron.
```

```{prf:definition} SDP formulation of an optimization problem
:label: def-extended-formulations-core-problem-sdp-formulation
:nonumber:

An *SDP formulation* of the problem is defined in the same way, with a spectrahedron in place of
the polyhedron. Its *size* is the size of the spectrahedron.
```

```{prf:definition} LP formulation complexity
:label: def-extended-formulations-core-fc-lp
:nonumber:

The *LP formulation complexity* $\operatorname{fc}_{\mathrm{LP}}$ of an optimization problem with
guarantees $C$ and $S$ is the least size of an LP formulation in some $\mathbb{R}^d$, and
$\infty$ if there is none.
```

```{prf:definition} SDP formulation complexity
:label: def-extended-formulations-core-fc-sdp
:nonumber:

The *SDP formulation complexity* $\operatorname{fc}_{\mathrm{SDP}}$ is the least size of an SDP
formulation in some $\mathbb{R}^d$, and $\infty$ if there is none.
```

For $\tau = 1$ the last condition on a formulation says that the maximum of the linearized
objective $w_f$ over the polyhedron is at most $C(f)$. These are the definitions of
@braun2014affine [Definitions 2.5 and 2.8], with the sign as in the work of Braun, Pokutta and Roy
[@braun2015strong].

```{prf:proposition} The LP formulation complexity through formulations
:label: prop-extended-formulations-core-fc-lp-spec
:nonumber:

Let $\tau \ne 0$. Then $\operatorname{fc}_{\mathrm{LP}} \le r$ if and only if the problem has an
LP formulation with $r$ inequalities in some $\mathbb{R}^d$. An LP formulation in any real vector
space, with finitely many inequalities, bounds $\operatorname{fc}_{\mathrm{LP}}$ by their number.
```

```{prf:proposition} The SDP formulation complexity through formulations
:label: prop-extended-formulations-core-fc-sdp-spec
:nonumber:

Let $\tau \ne 0$. Then $\operatorname{fc}_{\mathrm{SDP}} \le r$ if and only if the problem has an
SDP formulation of size $r$ in some $\mathbb{R}^d$. An SDP formulation in any real vector space
bounds $\operatorname{fc}_{\mathrm{SDP}}$ by its size.
```

```{prf:theorem} Factorization theorem for formulation complexity
:label: thm-extended-formulations-core-problem-factorization
:nonumber:

Let $\tau \ne 0$, and let $M$ be the slack matrix of an optimization problem with guarantees $C$
and $S$. Then $\operatorname{fc}_{\mathrm{LP}} = \operatorname{rank}_{\mathrm{LP}} M$ and
$\operatorname{fc}_{\mathrm{SDP}} = \operatorname{rank}_{\mathrm{SDP}} M$.
```

This is the factorization theorem of @braun2014affine [Theorem 3.5]. A formulation of the problem
is a formulation of its slack matrix with the functions $\tau\,(C(f) - w_f)$, and a formulation
of the slack matrix with functions $w'_f$ is a formulation of the problem with
$w_f = C(f) - w'_f / \tau$. So the theorem is the one for matrices.

```{prf:proposition} Monotonicity in the guarantees
:label: prop-extended-formulations-core-guarantee-monotone
:nonumber:

Let $\tau \ne 0$. If $\tau C_2 \le \tau C_1$ and $\tau S_1 \le \tau S_2$ for all instances, then
the LP and the SDP formulation complexity with guarantees $C_1, S_1$ are at most those with
guarantees $C_2, S_2$.
```

The formulation complexity does not refer to a polytope. Polytopes appear when the problem is
encoded, the solutions as points and the instances as affine functions.

```{prf:theorem} Formulation complexity through an encoding
:label: thm-extended-formulations-core-problem-encoding
:nonumber:

Let $\tau \ne 0$. Let $p_s$ be points of a finite-dimensional real vector space and $w_f$ affine
functions with $w_f(p_s) = \operatorname{val}_f(s)$ for all solutions $s$ and all instances $f$
that satisfy the soundness guarantee. Let $P$ be the convex hull of the points $p_s$, and let
$Q$ be the set of all $x$ with $\tau\, w_f(x) \le \tau\, C(f)$ for all these $f$. Then
$\operatorname{fc}_{\mathrm{LP}} = \operatorname{xc}(P, Q)$ and
$\operatorname{fc}_{\mathrm{SDP}} = \operatorname{xc}_{\mathrm{SDP}}(P, Q)$.
```

The slack matrix of the problem is the slack matrix of the pair, so this is the factorization
theorem for pairs. In particular the two complexities of the pair are the same for all encodings
of a problem.

```{prf:theorem} Formulation complexity and extension complexity
:label: thm-extended-formulations-core-problem-exact
:nonumber:

In the setting of the previous theorem let $P = Q$. Then
$\operatorname{fc}_{\mathrm{LP}} = \operatorname{xc}(P)$ and
$\operatorname{fc}_{\mathrm{SDP}} = \operatorname{xc}_{\mathrm{SDP}}(P)$.
```

The hypothesis $P = Q$ says that the completeness guarantees describe the convex hull of the
encoded solutions. An example is the exact maximization over the vertices $p_s$ of a polytope,
with one instance for every inequality of a description of the polytope.

A *reduction* from one problem to another relates the two slack matrices, and bounds the
formulation complexity of the first problem by that of the second. The rules are stated for
matrices first.

```{prf:proposition} Shifts and row scaling
:label: prop-extended-formulations-core-row-operations
:nonumber:

Adding a nonnegative number to all entries of each row, and multiplying each row by a
nonnegative number, increase neither $\operatorname{rank}_{\mathrm{LP}}$ nor
$\operatorname{rank}_{\mathrm{SDP}}$.
```

```{prf:theorem} Affine reductions, for matrices
:label: thm-extended-formulations-core-affine-reduction-rank
:nonumber:

Let $M_1$ have rows $I_1$ and columns $J_1$, and $M_2$ rows $I_2$ and columns $J_2$. Let
$A_i \subseteq I_2$ and $B_j \subseteq J_2$ be finite sets and $R_{il}, C_{mj}, t_i \ge 0$
numbers with $\sum_{m \in B_j} C_{mj} = 1$, such that for all $i \in I_1$ and $j \in J_1$

$$
(M_1)_{ij} = \sum_{l \in A_i} \sum_{m \in B_j} R_{il}\, (M_2)_{lm}\, C_{mj} + t_i .
$$

Then $\operatorname{rank}_{\mathrm{LP}} M_1 \le \operatorname{rank}_{\mathrm{LP}} M_2$ and
$\operatorname{rank}_{\mathrm{SDP}} M_1 \le \operatorname{rank}_{\mathrm{SDP}} M_2$.
```

For finite matrices the hypothesis reads $M_1 = R M_2 C + t \mathbb{1}^\top$ with entrywise
nonnegative $R$, $C$ and $t$, where every column of $C$ sums to one. This is the matrix form of
an affine reduction [@braun2014affine, Remark 4.3]: an LP factorization
$M_2 = TU + \mu \mathbb{1}^\top$ gives the LP factorization
$M_1 = (RT)(UC) + (R\mu + t) \mathbb{1}^\top$ of the same size, and an SDP factorization is
transformed in the same way. With finite sets $A_i$ and $B_j$ the same computation works for
matrices with infinitely many rows and columns.

```{prf:theorem} Reductions with distortion, for matrices
:label: thm-extended-formulations-core-reduction-rank
:nonumber:

Let $M_1 = M_2[f, g] \circ N_1 + N_2$, the entrywise product of the submatrix of $M_2$ with rows
$f(i)$ and columns $g(j)$ with a matrix $N_1$, plus a matrix $N_2$. Then

$$
\begin{aligned}
\operatorname{rank}_{\mathrm{LP}} M_1 &\le \operatorname{rank}_{\mathrm{LP}} N_2 +
\operatorname{rank}_{\mathrm{LP}} N_1 + \operatorname{rank}_+ N_1 \cdot
\operatorname{rank}_{\mathrm{LP}} M_2 , \\
\operatorname{rank}_{\mathrm{SDP}} M_1 &\le \operatorname{rank}_{\mathrm{SDP}} N_2 +
\operatorname{rank}_{\mathrm{SDP}} N_1 + \operatorname{rank}_{\mathrm{psd}} N_1 \cdot
\operatorname{rank}_{\mathrm{SDP}} M_2 .
\end{aligned}
$$
```

This is the reduction theorem for nonnegativity problems of Braun, Pokutta and Roy
[@braun2015strong, Theorem 2.22]; a nonnegativity problem is a nonnegative matrix with the
instances as rows and the solutions as columns. Write $M_2 = M_2' + a \mathbb{1}^\top$ with
$a \ge 0$ and $\operatorname{rank}_+ M_2' = \operatorname{rank}_{\mathrm{LP}} M_2$. Then
$M_1 = M_2'[f, g] \circ N_1 + D N_1 + N_2$ for the diagonal matrix $D$ with entries $a_{f(i)}$,
and the three terms are bounded by the rule for Hadamard products, by row scaling and by
subadditivity. Nothing is assumed about the signs of the entries: a matrix with a negative entry
has infinite rank. The slack matrix of a fractional optimization problem [@braun2015strong,
Section 4] has two rows for every instance, and the two statements for matrices apply to it as
well; this is carried out in the entry
[Strong reductions for extended formulations](../strong-reductions-extended-formulations/index.md).

For optimization problems $\mathcal{P}_1$ and $\mathcal{P}_2$ with signs $\tau_1, \tau_2 \ne 0$
and guarantees $C_1, S_1$ and $C_2, S_2$, write $\operatorname{fc}(\mathcal{P}_i)$ for the
formulation complexities with these guarantees.

```{prf:theorem} Affine reductions
:label: thm-extended-formulations-core-affine-reduction
:nonumber:

For every solution $s$ of $\mathcal{P}_1$ let $a_{s,u} \ge 0$, for $u$ in a finite set $B_s$ of
solutions of $\mathcal{P}_2$, be weights with $\sum_{u \in B_s} a_{s,u} = 1$. For every instance
$f$ of $\mathcal{P}_1$ that satisfies $S_1$ let $A_f$ be a finite set of instances of
$\mathcal{P}_2$ that satisfy $S_2$, with weights $b_{f,g} \ge 0$ and a number $\mu(f)$ such that

$$
\begin{aligned}
\tau_1 \operatorname{val}_f(s) &= \sum_{g \in A_f} \sum_{u \in B_s} b_{f,g}\, a_{s,u}\,
\tau_2 \operatorname{val}_g(u) + \mu(f) \quad \text{for all } s, \\
\tau_1 C_1(f) &\ge \sum_{g \in A_f} b_{f,g}\, \tau_2 C_2(g) + \mu(f) .
\end{aligned}
$$

Then
$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_1) \le
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_2)$ and
$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_1) \le
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_2)$.
```

This is the reduction of @braun2014affine [Definition 4.1 and Proposition 4.2]: instances are
rewritten as nonnegative combinations of instances plus a shift, and solutions as convex
combinations of solutions. It is stated there for two maximization problems; the signs give the
versions with minimization problems. The slack of $\mathcal{P}_1$ is the combination of the
slacks of $\mathcal{P}_2$ plus the nonnegative number
$\tau_1 C_1(f) - \sum_g b_{f,g} \tau_2 C_2(g) - \mu(f)$, so the theorem for matrices applies.

```{prf:theorem} Reductions with distortion
:label: thm-extended-formulations-core-problem-reduction
:nonumber:

Let $f \mapsto f^*$ map the instances and $s \mapsto s^*$ the solutions of $\mathcal{P}_1$ to
those of $\mathcal{P}_2$, and let $N_1$ and $N_2$ be matrices indexed by the instances and
solutions of $\mathcal{P}_1$. Suppose that for every instance $f$ that satisfies $S_1$, the
instance $f^*$ satisfies $S_2$ and, for all $s$,

$$
\tau_1 \bigl(C_1(f) - \operatorname{val}_f(s)\bigr)
= \tau_2 \bigl(C_2(f^*) - \operatorname{val}_{f^*}(s^*)\bigr)\, N_1(f, s) + N_2(f, s) .
$$

Then

$$
\begin{aligned}
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_1) &\le \operatorname{rank}_{\mathrm{LP}} N_2 +
\operatorname{rank}_{\mathrm{LP}} N_1 + \operatorname{rank}_+ N_1 \cdot
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_2) , \\
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_1) &\le \operatorname{rank}_{\mathrm{SDP}} N_2 +
\operatorname{rank}_{\mathrm{SDP}} N_1 + \operatorname{rank}_{\mathrm{psd}} N_1 \cdot
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_2) .
\end{aligned}
$$
```

This is the reduction mechanism of Braun, Pokutta and Roy [@braun2015strong, Definition 3.1 and
Theorem 3.2]. The identity is needed only for the instances that satisfy $S_1$.

```{prf:theorem} Reductions by maps
:label: thm-extended-formulations-core-map-reduction
:nonumber:

Let $f \mapsto f^*$ and $s \mapsto s^*$ be maps as in the previous theorem. Suppose that for
every instance $f$ that satisfies $S_1$, the instance $f^*$ satisfies $S_2$ and there are
numbers $\rho(f), \sigma(f) \ge 0$ with, for all $s$,

$$
\tau_1 \bigl(C_1(f) - \operatorname{val}_f(s)\bigr)
= \rho(f)\, \tau_2 \bigl(C_2(f^*) - \operatorname{val}_{f^*}(s^*)\bigr) + \sigma(f) .
$$

Then
$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_1) \le
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_2)$ and
$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_1) \le
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_2)$.
```

This is the common case of both mechanisms, in which instances and solutions are translated by
maps and the slack is scaled and shifted; compare the simple reductions of @braun2014affine
[Corollary 4.4], which the entry
[Affine reductions for LPs and SDPs](../affine-reductions-lp-sdp/index.md) derives from it in a
corrected form. Monotonicity in the guarantees is the case of identity maps.

Hardness of approximation is usually transferred from a maximization problem with constant
guarantees to a problem with an approximation factor. For a maximization problem
$\mathcal{P}_1$ write $\operatorname{fc}(\mathcal{P}_1, c, s)$ for the formulation complexity
with completeness guarantee $c$ and soundness guarantee $s$ for all instances: the formulation
has value at most $c$ at every instance whose values are at most $s$. For a second problem
$\mathcal{P}_2$ with a bound $\operatorname{opt}_2$ on its values write
$\operatorname{fc}(\mathcal{P}_2, \rho)$ for the formulation complexity with approximation
factor $\rho$: the completeness guarantee is $\operatorname{opt}_2 / \rho$ for a minimization
problem and $\rho \operatorname{opt}_2$ for a maximization problem, and the soundness guarantee
is $\operatorname{opt}_2$.

```{prf:theorem} Reduction to a minimization problem
:label: thm-extended-formulations-core-reduction-to-min
:nonumber:

Let $f \mapsto f^*$ and $t \mapsto t^*$ be maps of the instances and the solutions of a
maximization problem $\mathcal{P}_1$ to those of a minimization problem $\mathcal{P}_2$, with a
number $\mu$ and numbers $\zeta(f) \ge 0$ such that for all $f$ and all solutions $t$

$$
\operatorname{val}_f(t) = \mu - \zeta(f) \operatorname{val}_{f^*}(t^*) .
$$

Let $\operatorname{opt}_2$ be a lower bound on the values of $\mathcal{P}_2$, and suppose that
$\zeta(f) \operatorname{opt}_2(f^*) \ge \mu - s$ for every instance $f$ whose values are at
most $s$. Then for $c, s < \mu$

$$
\operatorname{fc}(\mathcal{P}_1, c, s)
  \le \operatorname{fc} \Bigl( \mathcal{P}_2, \frac{\mu - s}{\mu - c} \Bigr) ,
$$

for LP and for SDP formulations.
```

```{prf:theorem} Reduction to a maximization problem
:label: thm-extended-formulations-core-reduction-to-max
:nonumber:

Let $f \mapsto f^*$ and $t \mapsto t^*$ be maps of the instances and the solutions of a
maximization problem $\mathcal{P}_1$ to those of a maximization problem $\mathcal{P}_2$, with a
number $\mu$ and numbers $\zeta(f) \ge 0$ such that for all $f$ and all solutions $t$

$$
\operatorname{val}_f(t) = \zeta(f) \operatorname{val}_{f^*}(t^*) - \mu .
$$

Let $\operatorname{opt}_2$ be an upper bound on the values of $\mathcal{P}_2$, and suppose that
$\zeta(f) \operatorname{opt}_2(f^*) \le \mu + s$ for every instance $f$ whose values are at
most $s$. Then for $\mu + c \ge 0$ and $\mu + s > 0$

$$
\operatorname{fc}(\mathcal{P}_1, c, s)
  \le \operatorname{fc} \Bigl( \mathcal{P}_2, \frac{\mu + c}{\mu + s} \Bigr) ,
$$

for LP and for SDP formulations.
```

These are the two forms of the reduction theorem of Bazzi, Fiorini, Pokutta and Svensson
[@bazzi2019small, Theorem 4.4], in the framework of @braun2014affine. Both are reductions by
maps: the slack of $\mathcal{P}_1$ is $\zeta(f)$ times the slack of $\mathcal{P}_2$ plus a
number that is nonnegative because the reduction is exact, which means that an instance with
small optimum is mapped to an instance with large cost, or with small value in the second
form.

## Entropy and mutual information

The lower bounds on the nonnegative rank by common information, in the work of Braun and Pokutta
[@braun2013common; @braun2014matching] and of Braun, Jain, Lee and Pokutta
[@braun2017information], are arguments about random variables. This section provides the
calculus they use; the facts are standard [@cover2006elements, Chapter 2]. Everything is finite
and elementary. A probability space is a finite set $\Omega$ with a distribution $P$, a random
variable is a function on $\Omega$ with values in a finite set, and a tuple of random variables is
a random variable. Entropies are measured in nats; dividing by $\log 2$ gives bits.

```{prf:definition} Distribution
:label: def-extended-formulations-core-distribution
:nonumber:

A *distribution* on a finite set is a nonnegative function with sum one.
```

```{prf:definition} Entropy
:label: def-extended-formulations-core-entropy
:nonumber:

The *entropy* of a function $p$ on a finite set is $H(p) = -\sum_a p(a) \log p(a)$, with
$0 \log 0 = 0$.
```

```{prf:definition} Law of a random variable
:label: def-extended-formulations-core-law
:nonumber:

The *law* of a random variable $X$ under $P$ assigns to a value $a$ the mass
$P[X = a] = \sum_{\omega : X(\omega) = a} P(\omega)$. The entropy $H[X]$ of $X$ is the entropy of
its law.
```

```{prf:definition} Conditional entropy
:label: def-extended-formulations-core-cond-entropy
:nonumber:

$H[X \mid Z] = H[X, Z] - H[Z]$.
```

```{prf:definition} Mutual information
:label: def-extended-formulations-core-mutual-info
:nonumber:

$I[X; Y] = H[X] + H[Y] - H[X, Y]$.
```

```{prf:definition} Conditional mutual information
:label: def-extended-formulations-core-cond-mutual-info
:nonumber:

$I[X; Y \mid Z] = H[X, Z] + H[Y, Z] - H[X, Y, Z] - H[Z]$.
```

```{prf:definition} Conditioning on an event
:label: def-extended-formulations-core-cond-on
:nonumber:

The distribution $P$ *conditioned on an event* $E$ is $P(\omega) / P(E)$ for $\omega \in E$ and
zero elsewhere. It is the zero function if $P(E) = 0$.
```

The definitions make sense for every function $P$. Most statements below need only that $P$ is
nonnegative, so they also hold after conditioning on an event of mass zero.

```{prf:proposition} Laws
:label: prop-extended-formulations-core-law-spec
:nonumber:

The law of a random variable under a distribution is a distribution. For every function $g$,
$\sum_a P[X = a]\, g(a) = \sum_\omega P(\omega)\, g(X(\omega))$. The law of $f(X)$ is the law of
$f$ under the law of $X$.
```

```{prf:proposition} Bounds on the entropy
:label: prop-extended-formulations-core-entropy-bounds
:nonumber:

$0 \le H(p) \le \log n$ for every distribution $p$ on $n$ points.
```

```{prf:lemma} Gibbs' inequality
:label: lem-extended-formulations-core-gibbs
:nonumber:

Let $q$ and $r$ be nonnegative functions on a finite set, with $q(s) = 0$ wherever $r(s) = 0$.
Then

$$
\sum_s q(s) \bigl(\log r(s) - \log q(s)\bigr) \le \sum_s r(s) - \sum_s q(s) ,
$$

with equality only if $q = r$.
```

This is $\log t \le t - 1$ applied to $t = r(s) / q(s)$, and it is the only analytic input of the
section. With the uniform distribution as $r$ it gives the upper bound on the entropy.

```{prf:proposition} The entropy of a function of a random variable
:label: prop-extended-formulations-core-entropy-function
:nonumber:

$H[f(X)] \le H[X]$, with equality if $X$ is a function of $f(X)$.
```

In particular the entropy of a tuple does not depend on the order and the grouping of its
members, and $H[X, Z] \ge H[Z]$.

```{prf:theorem} Strong subadditivity
:label: thm-extended-formulations-core-strong-subadditivity
:nonumber:

$I[X; Y \mid Z] \ge 0$ for nonnegative $P$, that is,
$H[X, Y, Z] + H[Z] \le H[X, Z] + H[Y, Z]$.
```

Apply Gibbs' inequality to the joint law $q$ of $(X, Y, Z)$ and to
$r(x, y, z) = P[x, z]\, P[y, z] / P[z]$. Both have the total mass of $P$, and
$\sum q \log r = -H[X, Z] - H[Y, Z] + H[Z]$.

```{prf:proposition} Bounds on the conditional entropy
:label: prop-extended-formulations-core-cond-entropy-bounds
:nonumber:

For a distribution $P$ and a random variable $X$ with values in a set of $n$ elements,
$0 \le H[X \mid Y, Z] \le H[X \mid Z] \le H[X] \le \log n$.
```

```{prf:proposition} Bounds on mutual information
:label: prop-extended-formulations-core-mutual-info-bounds
:nonumber:

For a distribution $P$: $I[X; Y \mid Z] = I[Y; X \mid Z] \le H[X \mid Z]$; given a constant
random variable, $I[X; Y \mid Z]$ is $I[X; Y]$; and $I[X; Y] \ge 0$.
```

```{prf:proposition} Chain rules
:label: prop-extended-formulations-core-chain-rule
:nonumber:

For nonnegative $P$,

$$
\begin{aligned}
H[X, Y \mid Z] &= H[Y \mid Z] + H[X \mid Y, Z] , \\
I[X, X'; Y \mid Z] &= I[X; Y \mid Z] + I[X'; Y \mid X, Z] , \\
I[Y; X, X' \mid Z] &= I[Y; X \mid Z] + I[Y; X' \mid X, Z] .
\end{aligned}
$$
```

```{prf:proposition} Data processing
:label: prop-extended-formulations-core-data-processing
:nonumber:

For nonnegative $P$ and every function $f$: $I[f(X); Y \mid Z] \le I[X; Y \mid Z]$,
$I[Y; f(X) \mid Z] \le I[Y; X \mid Z]$ and $H[f(X) \mid Z] \le H[X \mid Z]$.
```

```{prf:theorem} Conditional independence
:label: thm-extended-formulations-core-conditional-independence
:nonumber:

For nonnegative $P$, $I[X; Y \mid Z] = 0$ if and only if
$P[x, y, z]\, P[z] = P[x, z]\, P[y, z]$ for all values $x$, $y$, $z$. This holds whenever
$P[x, y, z] = f(x, z)\, g(y, z)$ for some functions $f$ and $g$.
```

The first statement is the case of equality in Gibbs' inequality. Random variables with
$I[X; Y \mid Z] = 0$ are *conditionally independent* given $Z$.

```{prf:proposition} Conditioning on an independent variable
:label: prop-extended-formulations-core-conditioning-monotone
:nonumber:

If $X$ and $C$ are conditionally independent given $(Y, Z)$, then
$I[X; Y \mid C, Z] \le I[X; Y \mid Z]$.
```

```{prf:proposition} Conditioning as an average
:label: prop-extended-formulations-core-conditioning-average
:nonumber:

Let $P$ be nonnegative and let $P_c$ be $P$ conditioned on the event $Z = c$, a distribution if
$P[Z = c] \ne 0$. Then

$$
H[X \mid Z] = \sum_c P[Z = c]\, H_{P_c}[X] , \qquad
I[X; Y \mid Z] = \sum_c P[Z = c]\, I_{P_c}[X; Y] .
$$
```

This is the usual definition of the conditional quantities, as expectations over the condition.
Conditioning on an event and on a random variable at once is conditioning on the random variable
under the distribution conditioned on the event.

```{prf:proposition} Product distributions
:label: prop-extended-formulations-core-entropy-product
:nonumber:

$H(p \otimes q) = H(p) + H(q)$ for functions $p$ and $q$ with sum one, where
$(p \otimes q)(a, b) = p(a)\, q(b)$.
```

The next three statements are the direct sum property: independent random variables together
carry at least the sum of their information about another random variable.

```{prf:proposition} Direct sum, for two variables
:label: prop-extended-formulations-core-direct-sum-pair
:nonumber:

If $X_1$ and $X_2$ are conditionally independent given $Z$, then
$I[X_1; Y \mid Z] + I[X_2; Y \mid Z] \le I[X_1, X_2; Y \mid Z]$.
```

It follows from the identity $I[X_1, X_2; Y \mid Z] + I[X_1; X_2 \mid Z] = I[X_1; Y \mid Z] +
I[X_2; Y \mid Z] + I[X_1; X_2 \mid Y, Z]$.

```{prf:proposition} Subadditivity of the conditional entropy
:label: prop-extended-formulations-core-cond-entropy-subadditive
:nonumber:

For a family $X = (X_i)_{i \in \iota}$ of random variables with values in the same set, indexed
by a finite set, and nonnegative $P$,

$$
H[X \mid W] \le \sum_i H[X_i \mid W] .
$$

Equality holds if $P[X = x, W = c] = P[W = c] \prod_i g_i(x_i, c)$ for some functions $g_i$.
```

```{prf:theorem} Direct sum
:label: thm-extended-formulations-core-direct-sum
:nonumber:

Let $X = (X_i)_{i \in \iota}$ be a family of random variables and $P$ nonnegative, with
$P[X = x, Z = c] = P[Z = c] \prod_i g_i(x_i, c)$ for some functions $g_i$. Then

$$
\sum_i I[X_i; Y \mid Z] \le I[X; Y \mid Z] .
$$
```

The hypothesis says that the $X_i$ are mutually independent given $Z$; any product
representation will do, the factors need not be the conditional laws. Then
$I[X; Y \mid Z] = H[X \mid Z] - H[X \mid Y, Z]$, where the first term is the sum of the
$H[X_i \mid Z]$ and the second is at most the sum of the $H[X_i \mid Y, Z]$.

```{prf:proposition} Information depends only on the joint law
:label: prop-extended-formulations-core-information-of-law
:nonumber:

If the triples $(X, Y, Z)$ and $(X', Y', Z')$ of random variables, on two finite probability
spaces, have the same joint law, then $I[X; Y \mid Z] = I[X'; Y' \mid Z']$. In particular, for
a map $\Phi$ into a second finite set and random variables $A, B, C$ on that set, the conditional
mutual information of $A, B, C$ under the law of $\Phi$ is
$I[A \circ \Phi; B \circ \Phi \mid C \circ \Phi]$.
```

All entropies in the definition are entropies of marginals of the joint law. The second form
moves a computation from one probability space to another along any map, which need not be
injective.

## Common information

Wyner's common information [@wyner1975common] of two random variables $A$ and $B$ is the least
information $I[A, B; \Pi]$ that a third random variable $\Pi$ must have about them to make them
conditionally independent. Braun and Pokutta [@braun2013common] use it for matrices. A
nonnegative matrix $M$ with finitely many rows and columns is the distribution of a random row
$A$ and a random column $B$, up to scaling, and a nonnegative factorization $M = TU$ is a *seed*
$\Pi$: the index of the rank-one term, with joint weights $T_{a\pi} U_{\pi b}$. Since a seed with
$r$ values carries at most $\log r$ of information, common information bounds the nonnegative
rank from below.

Lower bounds on common information are proved for a conditional version
[@braun2013common, Definition 3.1]: $I[A, B; \Pi \mid Z]$ for a condition $Z$, an event or a
random variable or both, where the seed must be independent of $Z$ given $(A, B)$. Then the
joint distribution of the condition and of $(A, B, \Pi)$ depends on $Z$ only through the
conditional probabilities $\omega_z(a, b)$ of the condition $z$ given the row $a$ and the column
$b$. So a *condition* is here a finite family $\omega = (\omega_z)$ of nonnegative matrices of
the format of $M$.

```{prf:definition} Induced distribution
:label: def-extended-formulations-core-induced-law
:nonumber:

The *induced distribution* of $M$ gives the pair $(a, b)$ of a row and a column the probability
$M_{ab} / \sum_{a', b'} M_{a'b'}$.
```

```{prf:definition} Seed distribution
:label: def-extended-formulations-core-seed-law
:nonumber:

For a condition $\omega$ and matrices $T$ and $U$ with a common finite index set of columns of
$T$ and rows of $U$, the *seed distribution* is the distribution on the quadruples
$(z, a, b, \pi)$ proportional to $\omega_z(a, b)\, T_{a\pi}\, U_{\pi b}$, and the zero function
if all these weights vanish. Its coordinates are the random variables $Z$, $A$, $B$ and $\Pi$.
```

```{prf:definition} Information of a seed
:label: def-extended-formulations-core-seed-info
:nonumber:

The *information of the seed* given the condition is $I[A, B; \Pi \mid Z]$ under the seed
distribution.
```

```{prf:definition} Common information given a condition
:label: def-extended-formulations-core-common-info-given
:nonumber:

The *common information* $C[M \mid \omega]$ of $M$ given the condition $\omega$ is the infimum
of the information of the seeds over all nonnegative factorizations $M = TU$.
```

```{prf:definition} Common information
:label: def-extended-formulations-core-common-info
:nonumber:

The *common information* $C[M]$ of $M$ is its common information given the trivial condition,
which has one value and weight one everywhere.
```

Seeds have finitely many values here, while @braun2013common allow arbitrary seeds. So the
quantity defined here is at least theirs, and it serves the same purpose: a lower bound proved
for all seeds holds for the finite ones, and the bound by the nonnegative rank below is about
finite seeds. Numbers of results of @braun2013common and of @braun2017information refer to the
full versions, ECCC TR13-056 (revision 5) and TR13-158 (revision 3).

```{prf:proposition} A seed refines the matrix
:label: prop-extended-formulations-core-seed-marginal
:nonumber:

Under the seed distribution of a nonnegative factorization of $M$, the triple $(Z, A, B)$ has
the distribution proportional to $\omega_z(a, b)\, M_{ab}$, whatever the factorization.
```

For the trivial condition, $(A, B)$ has the induced distribution of $M$. In general
$I[A; B \mid Z]$ and the conditional entropies of $A$ and $B$ are properties of $M$ and
$\omega$, and only the seed varies.

```{prf:proposition} Seeds make rows and columns independent
:label: prop-extended-formulations-core-seed-independence
:nonumber:

Let $\omega_z(a, b) = f_z(a)\, g_z(b)$ with nonnegative values, and let $T$ and $U$ be
nonnegative. Under the seed distribution, $A$ and $B$ are conditionally independent given
$(\Pi, Z)$, and $I[A; B \mid Z] \le I[A, B; \Pi \mid Z]$.
```

The trivial condition is of this form, and so are the conditions that restrict rows and columns
separately, as in the lower bound for unique disjointness of @braun2013common [Theorem 4.1].

```{prf:lemma} Bounds on the information of a seed
:label: lem-extended-formulations-core-seed-info-bounds
:nonumber:

For a nonnegative condition and nonnegative $T$ and $U$ with $r$ columns of $T$, the information
of the seed lies between $0$ and $\log r$.
```

```{prf:proposition} The common information through seeds
:label: prop-extended-formulations-core-common-info-spec
:nonumber:

Let $\omega$ be a nonnegative condition. Then $C[M \mid \omega] \ge 0$, and
$C[M \mid \omega]$ is at most the information of the seed of every nonnegative factorization of
$M$, with any finite index set. If $M$ is entrywise nonnegative and every seed has information at
least $c$, then $C[M \mid \omega] \ge c$.
```

```{prf:theorem} Common information and the nonnegative rank
:label: thm-extended-formulations-core-common-info-le-log-rank
:nonumber:

$C[M \mid \omega] \le \log \operatorname{rank}_+ M$ for every nonnegative condition $\omega$.
```

This is Lemma 3.4 of @braun2013common: the seed $\Pi$ of a factorization of size $r$ has
$I[A, B; \Pi \mid Z] \le H[\Pi \mid Z] \le H[\Pi] \le \log r$. In bits it reads
$\operatorname{rank}_+ M \ge 2^{C[M \mid \omega]}$. To bound the nonnegative rank from below one
bounds $I[A, B; \Pi \mid Z]$ from below for an arbitrary factorization, with the calculus of the
previous section on the seed distribution.

```{prf:proposition} Scaling
:label: prop-extended-formulations-core-common-info-scale
:nonumber:

$C[cM \mid \omega] = C[M \mid \omega]$ and $C[M \mid c\,\omega] = C[M \mid \omega]$ for $c > 0$.
```

```{prf:proposition} Bounds on the common information
:label: prop-extended-formulations-core-common-info-bounds
:nonumber:

Let $M$ be entrywise nonnegative, with random row $A$ and random column $B$ of the induced
distribution. Then $I[A; B] \le C[M] \le \min\{H[A], H[B]\}$.
```

These are the general bounds of @braun2017information [Fact 2.6]. The lower bound holds for
every seed by the previous proposition. For the upper bounds, the factorizations $M = 1 \cdot M$
and $M = M \cdot 1$ have the seeds $\Pi = A$ and $\Pi = B$.

```{prf:proposition} The identity matrix
:label: prop-extended-formulations-core-common-info-identity
:nonumber:

The common information of the $n \times n$ identity matrix, $n \ge 1$, is $\log n$.
```

Here $I[A; B] = H[A] = \log n$, and the nonnegative rank is $n$: the bound of the theorem is
attained.

```{prf:proposition} Relabelling
:label: prop-extended-formulations-core-common-info-relabel
:nonumber:

Let $M$ be entrywise nonnegative and $\omega$ a nonnegative condition. Renaming the rows, the
columns and the values of the condition by bijections does not change
$C[M \mid \omega]$. In particular $C[M]$ does not depend on the names of the rows and columns of
$M$.
```

A factorization of the renamed matrix is a renamed factorization, and its seed distribution is
the image of the original one under a bijection of the probability space.

Without a condition, the information of a seed has a closed form in the rank-one terms of the
factorization.

```{prf:definition} Entropy mass
:label: def-extended-formulations-core-entropy-mass
:nonumber:

The *entropy mass* of a real vector $x$ with sum $s$ is
$G(x) = -\sum_i x_i \log x_i + s \log s$.
```

```{prf:proposition} The entropy mass
:label: prop-extended-formulations-core-entropy-mass
:nonumber:

For a nonnegative vector $x$ with sum $s > 0$, the entropy mass is $s$ times the entropy of the
distribution $x / s$.
```

```{prf:proposition} The information of a seed
:label: prop-extended-formulations-core-seed-info-formula
:nonumber:

Let $M = TU$ be a nonnegative factorization of a matrix with sum of entries $w > 0$. Let
$x_k$ be the $k$-th column of $T$ and $y_k$ the $k$-th row of $U$, with sums $t_k$ and $u_k$.
Then the seed $\Pi$ of the factorization satisfies

$$
I[A, B; \Pi] = H[M] - \frac{1}{w} \sum_k \bigl(u_k\, G(x_k) + t_k\, G(y_k)\bigr),
$$

where $H[M]$ is the entropy of the induced distribution of $M$.
```

The seed takes the value $k$ with probability $t_k u_k / w$, and given $\Pi = k$ the row and
the column are independent with the distributions $x_k / t_k$ and $y_k / u_k$. So the subtracted
term is $H[A, B \mid \Pi]$, and the formula is $I[A, B; \Pi] = H[A, B] - H[A, B \mid \Pi]$.
The entry
[Information-theoretic approximations of the nonnegative rank](../information-theoretic-nonnegative-rank/index.md)
derives the dual bound on common information from it, and
[Common information and hyperplane separation are incomparable](../common-information-hsb/index.md)
uses it to compare its product seeds with factorizations.

## Symmetric formulations

The first lower bounds on extended formulations were for symmetric ones
[@yannakakis1991expressing], and requiring symmetry can increase the size of a formulation
[@kaibel2012symmetry]. This section follows the algebraic approach of Braun and Pokutta
[@braun2012algebraic], in the language of factorizations. A group $G$ acts on the rows and the
columns of a matrix, or by affine maps on the space of a set.

```{prf:definition} Invariant matrix
:label: def-extended-formulations-core-invariant-matrix
:nonumber:

For a group $G$ acting on the rows and the columns of a matrix $M$, the matrix is *invariant* if
$M_{gi,\,gj} = M_{ij}$ for all $g \in G$.
```

```{prf:definition} Symmetric LP factorization
:label: def-extended-formulations-core-symmetric-lp-factorization
:nonumber:

Let $G$ act on the rows and the columns of $M$ and on a finite set $K$. A *symmetric LP
factorization* of $M$ is an LP factorization $M = TU + \mu \mathbb{1}^\top$ indexed by $K$ with
invariant $T$ and $U$ and with $\mu_{gi} = \mu_i$.
```

```{prf:definition} Symmetric LP formulation
:label: def-extended-formulations-core-symmetric-lp-formulation
:nonumber:

Let $G$ act on the rows and the columns of $M$, on the index set $K$ of the inequalities, and by
affine maps $\rho_g$ on a real vector space. An LP formulation of $M$ in this space, with
polyhedron $\{x \in L : s_k(x) \ge 0,\ k \in K\}$, points $p_j$ and functions $w_i$, is
*symmetric* if for all points $x$ of the polyhedron $\rho_g(x) \in L$,
$s_{gk}(\rho_g(x)) = s_k(x)$ and $w_{gi}(\rho_g(x)) = w_i(x)$, and if
$p_{gj} = \rho_g(p_j)$.
```

```{prf:definition} Symmetric extension
:label: def-extended-formulations-core-symmetric-extension
:nonumber:

Let $G$ act by affine maps $\eta_g$ on the space of a set $P$, by affine maps $\rho_g$ on
another space, and on a set $K$. An extension of $P$ in the second space, with polyhedron
$\{x \in L : s_k(x) \ge 0,\ k \in K\}$ and projection $\pi$, is *symmetric* if for all points
$x$ of the polyhedron $\rho_g(x) \in L$, $s_{gk}(\rho_g(x)) = s_k(x)$ and
$\pi(\rho_g(x)) = \eta_g(\pi(x))$.
```

In a symmetric formulation the group permutes the inequalities, so it maps the polyhedron to
itself. The symmetric extensions of @braun2012algebraic [Definition 2.2] ask only that the
polyhedron, there a polytope, is mapped to itself and that the projection is compatible with the
actions. An irredundant description of such a polytope, normalized at a point fixed by the
group, is then permuted by the group. The entry
[Symmetric formulations of the spanning-tree polytope](../spanning-tree-symmetric-ef/index.md)
contains a reduction of this kind, for the symmetric group acting on the edge space: there the
two notions give the
[same sizes](../spanning-tree-symmetric-ef/index.md#prop-spanning-tree-symmetric-ef-normal-form).
The reduction is not part of this entry.

```{prf:proposition} Averaging
:label: prop-extended-formulations-core-symmetric-average
:nonumber:

Let $G$ be finite, and let $M = TU + \mu \mathbb{1}^\top$ be an LP factorization with invariant
$M$ and $U$. Then $M = T'U + \mu' \mathbb{1}^\top$ is a symmetric LP factorization for
$T'_{ik} = \frac{1}{|G|} \sum_g T_{gi,\,gk}$ and $\mu'_i = \frac{1}{|G|} \sum_g \mu_{gi}$.
```

```{prf:theorem} From a symmetric formulation to a symmetric factorization
:label: thm-extended-formulations-core-symmetric-formulation-factorization
:nonumber:

Let $G$ be finite. A symmetric LP formulation of $M$ with finitely many inequalities $s_k$,
$k \in K$, and points $p_j$ gives a symmetric LP factorization
$M = TU + \mu \mathbb{1}^\top$ indexed by $K$ with $U_{kj} = s_k(p_j)$.
```

```{prf:theorem} From a symmetric factorization to a symmetric formulation
:label: thm-extended-formulations-core-symmetric-factorization-formulation
:nonumber:

A symmetric LP factorization $M = TU + \mu \mathbb{1}^\top$ indexed by $K$ is a symmetric LP
formulation of $M$ over the nonnegative orthant of $\mathbb{R}^K$, with the columns of $U$ as
points and the functions $w_i(x) = \sum_k T_{ik} x_k + \mu_i$. The group acts by permuting the
coordinates, $(\rho_g x)_k = x_{g^{-1}k}$.
```

The slacks $s_k(p_j)$ of the points are invariant by the definition of a symmetric formulation,
and so is $M$. The multipliers of Farkas' lemma need not be, and averaging repairs this. Together
the two theorems are the factorization theorem for symmetric formulations: a matrix has a
symmetric LP formulation with inequalities indexed by a $G$-set $K$ if and only if it has a
symmetric LP factorization indexed by $K$.

```{prf:lemma} Equivariant sections
:label: lem-extended-formulations-core-equivariant-section
:nonumber:

Let a finite group $G$ act by affine maps $\rho_g$ and $\eta_g$ on two real vector spaces. Let
$Q$ be a convex set in the first space with $\rho_g(Q) \subseteq Q$, and let $\pi$ be an affine
map with $\pi(\rho_g(x)) = \eta_g(\pi(x))$ on $Q$. Let $v_j$ be points with
$v_{gj} = \eta_g(v_j)$, each of the form $\pi(x)$ with $x \in Q$. Then there are $p_j \in Q$ with
$\pi(p_j) = v_j$ and $p_{gj} = \rho_g(p_j)$.
```

This is the invariant section of @braun2012algebraic [Lemma 2.5]: for arbitrary preimages
$u_j \in Q$ take $p_j = \frac{1}{|G|} \sum_g \rho_g(u_{g^{-1}j})$.

```{prf:theorem} From a symmetric extension to a symmetric factorization
:label: thm-extended-formulations-core-symmetric-extension-factorization
:nonumber:

Let a set $P$ have a symmetric extension for a finite group $G$, with inequalities indexed by
$K$. Let $v_j$ be points of $P$ with $v_{gj} = \eta_g(v_j)$, and let $h_i$ be affine functions
that are nonnegative on $P$, with $h_{gi}(\eta_g(x)) = h_i(x)$ on $P$. Then the slack matrix
$\bigl(h_i(v_j)\bigr)$ has a symmetric LP factorization indexed by $K$.
```

```{prf:theorem} From a symmetric factorization to a symmetric extension
:label: thm-extended-formulations-core-symmetric-factorization-extension
:nonumber:

Let $M = \bigl(h_i(v_j)\bigr)$ have a symmetric LP factorization $(T, U, \mu)$ indexed by $K$,
where $h_{gi}(\eta_g(x)) = h_i(x)$ for all $x$. Then the extension
$\{(x, y) : h_i(x) = \sum_k T_{ik} y_k + \mu_i,\ y \ge 0\}$ of the relaxation defined by the
factorization is symmetric, for the action $(x, y) \mapsto (\eta_g(x), \rho_g(y))$ with
$(\rho_g y)_k = y_{g^{-1}k}$.
```

These two theorems are the symmetric form of the factorization theorem for pairs. The relaxation
defined by the factorization contains the points $v_j$, and all $h_i$ are nonnegative on it, as
for factorizations without symmetry.

```{prf:lemma} Stabilizers
:label: lem-extended-formulations-core-stabilizer-rows
:nonumber:

Let $G$ act on the columns of a matrix $U$ and on its finite set $K$ of rows. If $U$ is
invariant, the row of $k$ is invariant under the stabilizer of $k$: $U_{k,\,gj} = U_{kj}$ for
$gk = k$. The index of the stabilizer of $k$ in $G$ is at most $|K|$.
```

The second statement is the orbit-stabilizer theorem
[@braun2012algebraic, Lemma 2.6 and Observation 2.7]. So in a symmetric factorization of size
$r$, every row of the right factor is invariant under a subgroup of index at most $r$.

```{prf:theorem} The certificate against symmetric factorizations
:label: thm-extended-formulations-core-symmetric-certificate-matrix
:nonumber:

Let $M = TU + \mu \mathbb{1}^\top$ be an LP factorization indexed by $K$, with finitely many
columns and with $U$ invariant under $G$. Let $c$ be a real function on the columns with
$\sum_j c_j = 1$. For every $k \in K$ let the columns be partitioned into blocks, each contained
in an orbit of the stabilizer of $k$, such that $\sum_{j \in F} c_j \ge 0$ for every block $F$.
Then $\sum_j M_{ij} c_j \ge 0$ for all rows $i$.
```

```{prf:theorem} The certificate against symmetric extensions
:label: thm-extended-formulations-core-symmetric-certificate
:nonumber:

Let a set $P$ have a symmetric extension for a finite group $G$, with inequalities indexed by
$K$. Let $v_j$ be finitely many points of $P$ with $v_{gj} = \eta_g(v_j)$, and let $c$ be a real
function on them with $\sum_j c_j = 1$. For every $k \in K$ let the points be partitioned into
blocks, each contained in an orbit of the stabilizer of $k$, such that
$\sum_{j \in F} c_j \ge 0$ for every block $F$. Then $\sum_j c_j v_j \in P$.
```

This is the lower bound black box of @braun2012algebraic [Theorem 5.1]. With an equivariant
section $p_j$, the slack $s_k(p_j)$ is constant on the blocks of $k$, so
$s_k(\sum_j c_j p_j) = \sum_F s_k(F) \sum_{j \in F} c_j \ge 0$, and the point $\sum_j c_j p_j$
of the polyhedron projects to $\sum_j c_j v_j$. An affine combination of the points with negative
coefficients is thus forced into $P$, as long as the sums over the blocks are nonnegative. A
lower bound follows by exhibiting such a combination outside $P$
[@braun2012algebraic, Remark 5.2]: if the extension has few inequalities, their stabilizers have
small index, hence are large and have few orbits. For symmetric and alternating groups the
subgroups of small index contain large alternating groups
[@dixon1996permutation, Theorems 5.2A and 5.2B];
this group theory is in the entry
[Subgroups of small index in the symmetric and alternating groups](../small-index-subgroups/index.md).

## Symmetric SDP formulations

For semidefinite formulations the group also acts on the index set of the matrices, by
permuting rows and columns at the same time. The notion and the lemma of this section are those
of Braun, Brown-Cohen, Huq, Pokutta, Raghavendra, Roy, Weitz and Zink [@braun2017matching], who
used them to show that the matching problem has no small symmetric SDP. Let a group $G$ act on
the instances and on the solutions of an optimization problem.

```{prf:definition} Symmetric SDP formulation of a problem
:label: def-extended-formulations-core-symmetric-sdp-formulation
:nonumber:

An SDP formulation of the problem, with the spectrahedron $\{x \in L : P(x) \succeq 0\}$, the
points $p_t$ and the functions $w_f$, is *symmetric* for $G$ if $G$ acts on the index set $K$ of
the matrices and on the space of the formulation by affine maps $\rho_g$ such that for all
$g \in G$ and all $x$ in the spectrahedron

- $\rho_g(x) \in L$,
- $P(\rho_g(x))_{gk, gl} = P(x)_{kl}$ for all $k, l \in K$,
- $p_{gt} = \rho_g(p_t)$ for all solutions $t$, and
- $w_{gf}(\rho_g(x)) = w_f(x)$ for all instances $f$ that satisfy the soundness guarantee.
```

In @braun2017matching [Definition 2.2] the space is the space of the matrices themselves, $P$
is the identity and $\rho_g$ is the permutation of rows and columns, and such a formulation is
called $G$-coordinate-symmetric. The four conditions are then the invariance of the affine
space, the form of the action, and the compatibility with solutions and with functions.

```{prf:theorem} Sums of squares from an SDP factorization
:label: thm-extended-formulations-core-sum-of-squares-factorization
:nonumber:

Let $M_{ij} = \operatorname{tr}(A_i B_j) + \mu_i$ be an SDP factorization with matrices indexed
by $K$, and let $h_{kl}(j) = (\sqrt{B_j})_{kl}$ be the entries of the positive semidefinite
square roots of the matrices $B_j$. Then $h_{kl} = h_{lk}$, and for every row $i$ and every
column $j$

$$
M_{ij} = \sum_{k, l \in K} \Bigl( \sum_{m \in K} (\sqrt{A_i})_{km}\, h_{ml}(j) \Bigr)^2
  + \mu_i .
$$

If a group acts on the columns and on $K$ such that $(B_{gj})_{gk, gl} = (B_j)_{kl}$, then
$h_{gk, gl}(gj) = h_{kl}(j)$.
```

The trace of $A B$ is the trace of $(\sqrt{A} \sqrt{B})(\sqrt{A} \sqrt{B})^\top$, the sum of
the squares of the entries of $\sqrt{A} \sqrt{B}$. A positive semidefinite matrix has only one
positive semidefinite square root, so the square root of a matrix with permuted rows and columns
is the square root with permuted rows and columns.

```{prf:theorem} Sums of squares for a symmetric SDP formulation
:label: thm-extended-formulations-core-symmetric-sdp-sum-of-squares
:nonumber:

Let an optimization problem have a symmetric SDP formulation of size $d$ for a group $G$. Then
there is a set $\mathcal{H}$ of at most $\binom{d + 1}{2}$ functions on the solutions, invariant
under the action $(g \cdot h)(s) = h(g^{-1} s)$ of $G$, such that for every instance $f$ that
satisfies the soundness guarantee there are functions $q_1, \dots, q_{d^2}$ in the span of
$\mathcal{H}$ and a constant $\mu_f \ge 0$ with

$$
\tau\,\bigl(C(f) - \operatorname{val}_f(s)\bigr) = \sum_j q_j(s)^2 + \mu_f
  \qquad \text{for all solutions } s .
$$
```

This is Lemma 2.3 of @braun2017matching. By the factorization theorem the slack matrix of the
problem has an SDP factorization whose column factors are the matrices $X^s = P(p_s)$ of the
solutions, and these satisfy $(X^{gs})_{gk, gl} = (X^s)_{kl}$. The set $\mathcal{H}$ consists
of the functions $s \mapsto (\sqrt{X^s})_{kl}$. The statement does not need that the problem or
its guarantees are symmetric, and of the four conditions it uses only the second and the third.

## Entries building on the core

The entries on papers about extended formulations import the core.

- **Lower bounds from the nonnegative rank.**
  [Exponential lower bounds for polytopes in combinatorial optimization](../exponential-lower-bounds-polytopes/index.md)
  is the entry of the paper from which the matrix of unique disjointness and the bounds for the
  correlation and the cut polytope above are taken; it carries them on to stable set polytopes
  and the traveling salesman polytope and adds one-way quantum protocols.
  [The extension complexity of the knapsack polytope](../knapsack-extension-complexity/index.md)
  projects a face of a knapsack polytope onto the correlation polytope, and
  [Approximation limits of linear programs (beyond hierarchies)](../approximation-limits-linear-programs/index.md)
  uses the rules for pairs, the factorization theorem for pairs and the dilates of the
  relaxation of the correlation polytope.
  [Average case polyhedral complexity of the maximum stable set problem](../average-case-stable-set/index.md)
  bounds the formulation complexity of the stable set problem of this page on random graphs,
  with the factorization theorem for problems and the count of the disjoint pairs.
  [On the existence of 0/1 polytopes with high semidefinite extension complexity](../semidefinite-extension-complexity-01-polytopes/index.md)
  counts the polytopes with a small PSD factorization of a slack matrix, starting from the
  factorization theorem for PSD extensions.
- **Common information.**
  [Common information and unique disjointness](../common-information-unique-disjointness/index.md),
  [Information-theoretic approximations of the nonnegative rank](../information-theoretic-nonnegative-rank/index.md)
  and
  [The matching polytope does not admit fully-polynomial size relaxation schemes](../matching-relaxation-schemes/index.md)
  bound the common information of a matrix from below, with the direct sum inequality, and
  conclude with the bound by the logarithm of the nonnegative rank.
- **Problems and reductions.** The matching entry and
  [No small linear program approximates vertex cover within a factor 2 − ε](../vertex-cover-linear-programs/index.md)
  state their results for the formulation complexity of optimization problems and use the
  reductions by maps and the reductions to problems with an approximation factor.
  [Affine reductions for LPs and SDPs](../affine-reductions-lp-sdp/index.md)
  puts the reductions by maps into the form with sizes and proportional guarantees, shows that
  this form fails as printed in the paper, and reduces MaxCUT to other constraint satisfaction
  problems.
  [Strong reductions for extended formulations](../strong-reductions-extended-formulations/index.md)
  applies the formulations of a matrix and the reductions with distortion to fractional
  optimization problems, whose slack matrix has two rows for every instance.
- **Symmetric formulations.**
  [An algebraic approach to symmetric extended formulations](../algebraic-symmetric-extended-formulations/index.md)
  proves lower bounds on the number of inequalities of symmetric extensions in the sense of
  this page, with the stabilizers of the inequalities and the logarithmic bound; the group
  theory it needs is in the entry
  [Subgroups of small index in the symmetric and alternating groups](../small-index-subgroups/index.md).
  [The matching problem has no small symmetric SDP](../matching-symmetric-sdp/index.md)
  starts from the symmetric SDP formulations of this page and the lemma that turns them into
  sums of squares, for the matching problem on odd sets, and uses the same theorem on subgroups
  of small index.

The entries of this list use each other only through exported theorems: the bounds of the entry
on common information and unique disjointness for the shifts of the matrix of unique
disjointness and for the dilates of the relaxation of the correlation polytope, the bound of the
matching entry for the matching problem on odd sets, and the theorem on subgroups of small
index. Objects that more than one of them needs are on this page.

## Earlier entries

Several entries of the archive predate this core and defined what they needed themselves. They
now use the notions of this page.
[Nonnegative rank of the spanning-tree slack matrix](../spanning-tree-min-split/index.md) states
its bound for the nonnegative rank defined here and constructs its factorization in the
[bundled form](#prop-extended-formulations-core-bundled-rank), a family of rank-one summands.
[LP hardness of approximation for polynomial-time solvable problems](../lp-hardness-in-p/index.md)
constructs its factorizations in the bundled form as well and works with linear programs that
carry dual certificates as data, for the slack matrix of a minimization problem. It proves with
the affine form of Farkas' lemma above that such certificates always exist, and takes its rank
bound for the matching matrix from
[The matching polytope does not admit fully-polynomial size relaxation schemes](../matching-relaxation-schemes/index.md).
[Common information and hyperplane separation are incomparable](../common-information-hsb/index.md)
defines the hyperplane separation bound as a number, normalized by the largest entry. Its
common information is the one defined here, in bits, and the entry proves that this is the
infimum over the product seeds of the normalized matrix.
[SDP hardness of approximation via shifted matching reductions](../sdp-hardness-in-p/index.md)
assumes a lower bound on the PSD rank defined here and works with semidefinite programs that
carry dual certificates as data.
[Exact LP extension complexity of planar Steiner tree polytopes](../planar-steiner-extension-complexity/index.md)
states its bounds for the extension complexity defined here and proves that it can be computed
from extensions with a list of equations in a coordinate space.
[Symmetric formulations of the spanning-tree polytope](../spanning-tree-symmetric-ef/index.md)
defines symmetric linear programs for the spanning-tree polytope, with a group action on the
space but none on the inequalities. Its polytope and its action on the edge space are those of
this page. It proves that a symmetric extension of this page is such a program, and that such a
program has the same image as a symmetric extension of this page on a subset of its
inequalities, so its lower bounds hold for the symmetric extensions of this page.

Three of the earlier entries continue another one and use its constructions directly.
[A quadratic ceiling for common-information bounds on spanning-tree slack matrices](../spanning-tree-common-information/index.md)
works with the factorization of the entry on the spanning-tree slack matrix and with the common
information in bits of the entry on common information and hyperplane separation; the entry on
symmetric formulations of the spanning-tree polytope uses the trees of the entry on the slack
matrix; and the entry on SDP hardness uses the matchings and joins of the entry on LP hardness.
The entry on LP hardness takes its rank bound from the matching entry, and the entry on
symmetric formulations of the spanning-tree polytope takes the theorem on subgroups of small
index, as exported theorems.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/ExtendedFormulations/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/extended-formulations-core.md
```
