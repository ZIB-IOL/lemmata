---
title: "On the existence of 0/1 polytopes with high semidefinite extension complexity [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/semidefinite-extension-complexity-01-polytopes.md
```

:::{note}
This entry formalizes the two existence theorems of the paper *On the existence of 0/1 polytopes
with high semidefinite extension complexity* by Jop Briët, Daniel Dadush and Sebastian Pokutta
[@briet2015existence]: there are 0/1 polytopes in dimension $n$ with semidefinite extension
complexity $2^{\Omega(n)}$ (Theorem 7), and polygons with $d$ integral vertices and
semidefinite extension complexity $\Omega((d/\log d)^{1/4})$ (Theorem 8). Both are proved with
explicit constants, by a counting argument as in the paper but along a shorter route: the
rescaling theorem of the paper (Theorem 6), which rests on John's theorem, is replaced by the
trace normalization of PSD factorizations, and descriptions of polytopes by inequalities with
integral coefficients are replaced by separating functions with small values. Theorem 6 is not
formalized. The entry builds on
[Extended formulations: the core](../extended-formulations-core/index.md). Numbers refer to the
arXiv version.
:::

:::{admonition} Errata
:class: warning

**Lemma 2, item 3.** The lemma states that the entries of the matrices $U_i$ are integer
multiples of $\delta/\Delta$ of absolute value at most $8 r^{3/2} \Delta$. The proof rounds an
eigendecomposition: the matrix is $\sum_k \bar\lambda_k \bar u_k \bar u_k^\top$, where
$\bar\lambda_k$ and the entries of $\bar u_k$ are integer multiples of $\delta/\Delta$. So its
entries are integer multiples of $(\delta/\Delta)^3$, and the bound shown is
$8 r^{3/2} \sqrt{\Delta}$. In the proof of Theorem 7 an entry can then take more values than the
stated $\Delta^{2 + o(1)}$; the bound of the theorem keeps its form, with another constant in
the last line of the proof. Here the entries of the matrices are rounded one by one.

**Proof of Theorem 8.** The proof applies Lemma 3 with $\Delta = (12 d^2)^2$. For $n = 2$ and
$N = 4 d^2$ the lemma has $\Delta = ((n+1) N)^{2n} = (12 d^2)^4$. The number of values of an
entry is then a higher power of $d$ than the stated $c\, d^{14}$, and the bound keeps its form.
:::

@rothvoss2013some showed by counting that some 0/1 polytopes in dimension $n$ have extension
complexity $2^{\Omega(n)}$: a polytope with a small extended formulation is determined by few
numbers of bounded size, and there are $2^{2^n}$ sets of 0/1 points. The paper carries this
over to semidefinite extended formulations. A semidefinite extension of a polytope gives a PSD
factorization of its slack matrix, and the difficulty is that the entries of the matrix do not
bound the factors. The paper solves it with a rescaling theorem: a PSD factorization of size
$r$ of a matrix with entries in $[0, \Delta]$ can be rescaled so that all factors have operator
norm at most $\sqrt{r \Delta}$.

For the counting argument less is needed. A PSD factorization with $N$ rows can be rescaled so
that the left factors add up to at most the identity; then the right factors have trace at
most $N \Delta$, and a bound that is exponential in $n$ is small enough. This entry combines
this with a second simplification. The paper describes the polytope by inequalities with
integral coefficients, and bounds the entries of the slack matrix by $(n+1)^{(n+1)/2}$. But
the argument needs only one inequality for every 0/1 point outside the set, valid for all
other 0/1 points and violated at this point by a fixed amount, and such inequalities exist
with slacks at most $n$.

## Trace normalization

Semidefinite extension complexity, PSD factorizations and the PSD rank are those of the
[core](../extended-formulations-core/index.md#def-extended-formulations-core-psd-factorization):
a PSD factorization of size $r$ of a matrix $M$ consists of positive semidefinite
$r \times r$ matrices $A_i$ and $B_j$ with $M_{ij} = \operatorname{tr}(A_i B_j)$.

```{prf:lemma} Trace normalization
:label: lem-semidefinite-extension-complexity-01-polytopes-trace-normalization
:nonumber:

Let $M$ be a matrix with finitely many rows and with a PSD factorization of size $r$. Then $M$
has a PSD factorization $(A'_i, B'_j)$ of size $r$ with

$$
\sum_i A'_i \preceq I, \qquad \operatorname{tr} B'_j = \sum_i M_{ij} \text{ for all } j .
$$

In particular $0 \preceq A'_i \preceq I$, and all entries of the matrices $A'_i$ lie in
$[-1, 1]$.
```

Let $P = \sum_i A_i$, with an eigendecomposition $P = Q \operatorname{diag}(\lambda) Q^\top$.
Let $S = P^{1/2}$, let $T$ be the pseudo-inverse of $S$, which inverts the positive eigenvalues
and keeps the eigenvalue $0$, and let $\Pi = T S$ be the projection onto the range of $P$. Put
$A'_i = T A_i T$ and $B'_j = S B_j S$. Since $0 \preceq A_i \preceq P$, the matrix $A_i$
vanishes on the kernel of $P$, so $\Pi A_i \Pi = A_i$ and
$\operatorname{tr}(A'_i B'_j) = \operatorname{tr}(\Pi A_i \Pi B_j) = M_{ij}$. Moreover
$\sum_i A'_i = T P T = \Pi$, and $\operatorname{tr} B'_j = \operatorname{tr}(\Pi B'_j) =
\sum_i \operatorname{tr}(A'_i B'_j)$. An entry of a positive semidefinite matrix is at most the
mean of the two diagonal entries in absolute value, and the diagonal entries of $A'_i$ are at
most $1$.

This is Lemma 2.13 of @fawzi2015positive, whose proof is written for an invertible $P$. The
rescaling theorem of the paper gives factors of operator norm at most $\sqrt{r \Delta}$ on both
sides, where $\Delta$ is the largest entry of $M$, independently of the number of rows.

## Separated points

```{prf:definition} Separated points
:label: def-semidefinite-extension-complexity-01-polytopes-separated
:nonumber:

Points $p_i \in \mathbb{R}^n$, $i \in \iota$, are *separated with values at most $\Delta$* by
the affine functions $\ell_i(z) = b_i + \langle a_i, z \rangle$ if for all $i$ and $j$

$$
\ell_i(p_i) \le -1, \qquad \ell_i(p_j) \ge 0 \text{ for } j \ne i, \qquad
\ell_i(p_j) \le \Delta .
$$
```

```{prf:proposition} Convex position
:label: prop-semidefinite-extension-complexity-01-polytopes-convex-position
:nonumber:

A point of a separated family is not in the convex hull of other points of the family.
```

So for a set $X$ of indices, the points $p_j$ with $j \in X$ are exactly the points of the
family in the polytope $\operatorname{conv}\{p_j : j \in X\}$, and the functions $\ell_i$ with
$i \notin X$ are nonnegative on this polytope.

```{prf:proposition} The points of the cube
:label: prop-semidefinite-extension-complexity-01-polytopes-cube-separated
:nonumber:

The points of $\{0, 1\}^n$ are separated with values at most $n$.
```

For $x \in \{0, 1\}^n$ the function

$$
\ell_x(z) = |x| - 1 + \sum_i (1 - 2 x_i)\, z_i
$$

is the Hamming distance to $x$ minus one at the points of $\{0, 1\}^n$.

```{prf:definition} The points of the parabola
:label: def-semidefinite-extension-complexity-01-polytopes-parabola-point
:nonumber:

For a natural number $t$ the point of the parabola is $(t, t^2) \in \mathbb{R}^2$.
```

```{prf:proposition} The points of the parabola
:label: prop-semidefinite-extension-complexity-01-polytopes-parabola-separated
:nonumber:

The points $(t, t^2)$, $t = 1, \dots, 2d$, are separated with values at most $4 d^2$.
```

The tangent at $(t, t^2)$, shifted by one, gives $\ell_t(x, y) = y - 2 t x + t^2 - 1$, with the
value $(s - t)^2 - 1$ at $(s, s^2)$.

## The counting theorem

```{prf:lemma} Bounded multipliers
:label: lem-semidefinite-extension-complexity-01-polytopes-bounded-multipliers
:nonumber:

A finite family of vectors in a real vector space of dimension $D$ has a subfamily of at most
$D$ vectors such that every vector of the family is a linear combination of the subfamily with
coefficients in $[-1, 1]$.
```

Choose a basis of the span among the vectors of the family, and among all subfamilies of this
size one whose determinant with respect to the basis is largest in absolute value. By Cramer's
rule, the coefficient of a vector $w$ at the $c$-th vector of the subfamily is the determinant
with $w$ in place $c$ divided by the largest determinant. The paper uses the same argument,
with volumes.

```{prf:definition} The bound of the counting theorem
:label: def-semidefinite-extension-complexity-01-polytopes-counting-bound
:nonumber:

For natural numbers $n$, $N$, $r$ and $\Delta$ let

$$
\beta(n, N, r, \Delta) = \bigl(N\, G^{r^2} + 1\bigr)^{D}, \qquad D = n + 1 + r^2, \quad
G = 8 D r N \Delta + 3 .
$$
```

```{prf:theorem} The counting theorem
:label: thm-semidefinite-extension-complexity-01-polytopes-counting
:nonumber:

Let $N$ points of $\mathbb{R}^n$ be separated with values at most $\Delta$, and let
$\mathcal{X}$ be a family of sets of these points whose convex hulls have semidefinite
extension complexity less than $r$. Then $|\mathcal{X}| \le \beta(n, N, r, \Delta)$.
```

Let $X$ be a member of the family. The matrix $M_{ij} = \ell_i(p_j)$, with rows $i \notin X$
and columns $j \in X$, consists of slacks of valid inequalities at points of
$\operatorname{conv}\{p_j : j \in X\}$. By the
[lower bound from a slack matrix](../extended-formulations-core/index.md#thm-extended-formulations-core-psd-slack-lower-bound-sdp)
of the core its SDP rank is less than $r$, and its
[PSD rank is at most one more](../extended-formulations-core/index.md#prop-extended-formulations-core-sdp-rank-bounds).
So $M$ has a PSD factorization $(A_i, B_j)$ of size $r$, normalized as in the lemma: the entries
of the $A_i$ lie in $[-1, 1]$, and $\operatorname{tr} B_j \le N \Delta$.

The rows $w_i = (a_i, b_i, A_i)$, $i \notin X$, lie in a space of dimension $D$. Take at most
$D$ of them that generate all rows with multipliers in $[-1, 1]$, and round the entries of
their matrices to the grid of the numbers $g/m - 1$, with $m = 4 D r N \Delta + 1$. The result
is a *system* of at most $D$ rows, each consisting of an index $i$ and an $r \times r$ table of
grid numbers. There are at most $\beta(n, N, r, \Delta)$ systems, and the system determines
$X$: a point $p_j$ of the family belongs to $X$ if and only if there is a positive semidefinite
$Y$ with $\operatorname{tr} Y \le N \Delta$ and

$$
\bigl| \ell_i(p_j) - \operatorname{tr}(\bar A_i Y) \bigr| \le \frac{1}{4D}
\quad \text{for all rows } (i, \bar A_i) \text{ of the system.}
$$

For $j \in X$ take $Y = B_j$: then $\ell_i(p_j) = \operatorname{tr}(A_i B_j)$, and rounding
changes the trace by at most $r \operatorname{tr}(Y) / m \le 1/(4D)$. For $j \notin X$ and any
such $Y$, every row of the system has $|\ell_i(p_j) - \operatorname{tr}(A_i Y)| \le 1/(2D)$
before rounding. The row $w_j$ is a combination of them with multipliers in $[-1, 1]$, and the
expression is linear in the row, so $|\ell_j(p_j) - \operatorname{tr}(A_j Y)| \le 1/2$. But
$\ell_j(p_j) \le -1$ and $\operatorname{tr}(A_j Y) \ge 0$.

## 0/1 polytopes

```{prf:theorem} 0/1 polytopes with high semidefinite extension complexity
:label: thm-semidefinite-extension-complexity-01-polytopes-zero-one-polytopes
:enumerator: 7

For every $n \ge 1$ there is a set $X \subseteq \{0, 1\}^n$ such that
$\operatorname{xc}_{\mathrm{PSD}}(\operatorname{conv} X) \ge r$ for every natural number $r$
with $64\, n\, r^4 \lt 2^n$.
```

With the largest such $r$ this reads

$$
\operatorname{xc}_{\mathrm{PSD}}(\operatorname{conv} X) \ge
\Bigl(\frac{2^n}{64\, n}\Bigr)^{1/4} - 1 ,
$$

which is of the order $2^{n/4} / n^{1/4}$; the paper has $2^{n/4} / (n \log n)^{1/4}$.

If all sets of points of $\{0, 1\}^n$ had semidefinite extension complexity less than $r$, the
counting theorem with $N = 2^n$ and $\Delta = n$ would give
$2^{2^n} \le \beta(n, 2^n, r, n)$. For $64 n r^4 \lt 2^n$ one has $G \le 2^{4n + 5}$ and
$\beta(n, 2^n, r, n) \le 2^E$ with $E = (n + 1 + (4n + 5) r^2)(n + 1 + r^2) \lt 2^n$.

```{prf:corollary} 0/1 polytopes with high extension complexity
:label: cor-semidefinite-extension-complexity-01-polytopes-zero-one-polytopes-linear
:nonumber:

For every $n \ge 1$ there is a set $X \subseteq \{0, 1\}^n$ such that
$\operatorname{xc}(\operatorname{conv} X) \ge r$ for every natural number $r$ with
$64\, n\, r^4 \lt 2^n$.
```

The semidefinite extension complexity is at most the extension complexity. For linear extended
formulations the theorem of @rothvoss2013some has the exponent $n/2$ in place of $n/4$.

## Polygons

```{prf:theorem} Integral polygons with high semidefinite extension complexity
:label: thm-semidefinite-extension-complexity-01-polytopes-integral-polygons
:enumerator: 8

For every $d$ there are $d$ integers $t$ with $1 \le t \le 2d$ such that the points $(t, t^2)$
are the vertices of a polygon $P$ with $\operatorname{xc}_{\mathrm{PSD}}(P) \ge r$ for every
natural number $r$ with $64\, r^4 (\lfloor \log_2 d \rfloor + 1) \lt d$.
```

The vertices lie in $\{1, \dots, 2d\} \times \{1, \dots, 4d^2\}$. In the formal statement,
"vertices of a polygon" reads: none of the $d$ points is in the convex hull of the others.
There are $\binom{2d}{d} \ge 2^d$ sets of $d$ of the $2d$ points, and the counting theorem with
$n = 2$, $N = 2d$ and $\Delta = 4 d^2$ gives a bound below $2^d$. For linear extended
formulations the corresponding bound $\Omega(\sqrt{d / \log d})$ is due to
@fiorini2012polygons.

:::{admonition} Stronger than the paper
:class: tip

- **Theorem 7.** There is a 0/1 polytope of semidefinite extension complexity at least $r$
  whenever $64\, n\, r^4 \lt 2^n$, a bound of the order $2^{n/4} / n^{1/4}$
  ([](#thm-semidefinite-extension-complexity-01-polytopes-zero-one-polytopes)). The paper has
  $\Omega(2^{n/4} / (n \log n)^{1/4})$. The factor $(\log n)^{1/4}$ is saved because the rows
  of the matrix are separating functions with values at most $n$.
- **Theorems 7 and 8.** Both bounds have explicit constants and hold for every $n \ge 1$ and
  every $d$ ([](#thm-semidefinite-extension-complexity-01-polytopes-integral-polygons)); the
  paper states them with $\Omega$.
:::

:::{note}
**Differences from the paper.** The proofs differ from those of the paper.

- The paper rescales PSD factorizations to factors of operator norm at most $\sqrt{r \Delta}$
  (Theorem 6), with John's theorem (Theorem 5) and the derivative of the largest eigenvalue
  (Lemma 1, Corollary 1). None of this is formalized. The trace normalization bounds the right
  factors by $N \Delta$, where $N$ is the number of rows; in the counting argument the rows
  are indexed by points of the family, so $N \le 2^n$ for 0/1 polytopes.
- The paper starts from a description of $\operatorname{conv} X$ by inequalities with integral
  coefficients of absolute value at most $(n+1)^{(n+1)/2}$ and uses the factorization theorem
  for this description (Theorem 4). Here the rows are the separating functions of the points
  outside $X$, with values at most $n$, and only the lower bound from a slack matrix is used.
  The price is the passage from the SDP rank to the PSD rank, which costs one in the size: a
  set with semidefinite extension complexity less than $r$ is counted with factorizations of
  size $r$.
- The rounding lemmas (Lemmas 2 and 3) are replaced by the counting theorem. Its rows contain
  the constant of the affine function, so the system has up to $n + 1 + r^2$ rows, and the
  empty set needs no separate treatment. The matrices of the rows are rounded entry by entry;
  the rounded matrices need not be positive semidefinite.
- The semidefinite extension complexity is that of the core, defined with spectrahedra in
  affine subspaces; it counts the size of the matrices, as in Definition 1 of the paper.
:::

## Coverage

This entry covers Theorem 7 and Theorem 8, with explicit constants, and the tools of the proofs
given here: the trace normalization, bounded multipliers and the counting theorem. Theorem 4,
the factorization theorem for semidefinite extensions, is in the core. Not covered are John's
theorem (Theorem 5), Lemma 1, Corollary 1, the rescaling theorem (Theorem 6) and the rounding
lemmas in the form of the paper (Lemmas 2 and 3).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/ZeroOnePSD/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/semidefinite-extension-complexity-01-polytopes.md
```
