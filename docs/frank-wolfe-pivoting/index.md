---
title: "The pivoting framework: Frank–Wolfe with active set size control [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-pivoting.md
```

:::{note}
This entry formalizes results of the paper *The pivoting framework: Frank-Wolfe algorithms with
active set size control* by Elias Wirth, Mathieu Besançon and Sebastian Pokutta
[@wirth2024pivoting]: the active set cleanup of the pivoting meta algorithm (Proposition 4.1,
corrected), the invariants of the pivoting meta algorithm (Theorem 4.2, corrected), the bound of the
active set size by the dimension (Theorem 5.1, Corollary 5.2), the decomposition of pairwise updates
(Section 3.1), and the active set identification of the blended pairwise algorithm over the simplex
(Lemmas 9.1 and 9.2, Theorem 9.3), with counterexamples to the pivot weights printed in Algorithm 5
and to Property 4 of Theorem 4.2; numbers refer to the arXiv version. States and updates are
weighted active sets in the sense of
[Frank–Wolfe: the core](../frank-wolfe-core/index.md),
and the identification holds for the runs of
[Blended pairwise conditional gradients: BPCG and LazyBPCG](../blended-pairwise-conditional-gradients/index.md).
:::

Frank–Wolfe variants such as the away-step and the blended pairwise algorithm write each iterate as
a convex combination of vertices, and the active set of vertices with positive weight can grow with
every iteration. By Carathéodory's theorem, $n + 1$ vertices always suffice in $\mathbb{R}^n$. The
pivoting meta algorithm keeps the active set this small after every update of the underlying
algorithm, at the cost of one pivot step of the simplex method whenever a new vertex enters.

## Lifting and states

A point $s \in \mathbb{R}^n$ is lifted to $\tilde s = (s, 0, 1) \in \mathbb{R}^{n+2}$. The algorithm
maintains an invertible basis whose vertex columns are the lifted active vertices; the other
columns, with a positive entry in row $n+1$, keep the basis invertible.

```{prf:definition} Lift
:label: def-frank-wolfe-pivoting-lift
:nonumber:

The lift of $x \in \mathbb{R}^n$ is $\tilde x = (x, 0, 1) \in \mathbb{R}^{n+2}$.
```

```{prf:definition} State
:label: def-frank-wolfe-pivoting-state
:nonumber:

A matrix $M \in \mathbb{R}^{(n+2) \times (n+2)}$ and weights $\lambda \in \mathbb{R}^{n+2}$ form a
*state* for $x$ if $M$ is invertible, $M_{n+1,:} \ge 0$, $M_{n+2,:} \ge 1$, $\lambda \ge 0$,
$M\lambda = \tilde x$, and every vertex column, that is, every column with $M_{n+1,i} = 0$, has
$\lambda_i \gt 0$ and $M_{n+2,i} = 1$.
```

```{prf:definition} Active set
:label: def-frank-wolfe-pivoting-active
:nonumber:

The active set of a state consists of the points whose lifts are the vertex columns of $M$.
```

```{prf:proposition} States are weighted active sets
:label: prop-frank-wolfe-pivoting-representation
:nonumber:

In a state for $x$, every active point has positive weight, and the active points with their
weights form a weighted active set of $x$ ([](#def-frank-wolfe-core-weighted-state)) over every
finite set $V$ that contains them: the weights are nonnegative, vanish off the active set, sum to
one and represent $x$.
```

Row $n+1$ of $M\lambda = \tilde x$ is a vanishing sum of nonnegative terms, so only vertex columns
carry weight; the vertex columns are distinct lifts, so they correspond to the active points, and
rows $1, \ldots, n$ and $n+2$ of $M\lambda = \tilde x$ give the convex combination. A point that is
not active has weight zero.

## The active set cleanup

After an update of the underlying algorithm, the new point is $y = \sum_{s \in T} \beta_s s$ with
weights $\beta$ positive exactly on a finite set $T$, which contains at most one point $v$ outside
the active set. Write $\mu$ for the weights $\beta$ of the points of the vertex columns of the basis
$N$, and zero on the other columns. If there is a new point $v$, let $Nr = -\tilde v$, let $k$ be a
ratio index, $r_k \lt 0$ with $-\mu_k/r_k \le -\mu_i/r_i$ whenever $r_i \lt 0$, and let
$\theta^\star = -\mu_k/r_k$.

```{prf:lemma} Updates are weighted active sets
:label: lem-frank-wolfe-pivoting-update
:nonumber:

Weights $\beta \ge 0$ that are positive exactly on $T$ with $\sum_{s \in T} \beta_s \tilde s = \tilde y$
are the same as a weighted active set $(T, \beta)$ of $y$ with positive weights, over every finite
set containing $T$.
```

Rows $1, \ldots, n$ and $n+2$ of the lifted sum are $\sum_{s \in T} \beta_s s$ and
$\sum_{s \in T} \beta_s$, and row $n+1$ vanishes. So the steps on weighted active sets of the core,
the Frank–Wolfe, away and pairwise steps of [](#lem-frank-wolfe-core-weighted-fw-step),
[](#lem-frank-wolfe-core-weighted-away-step) and [](#lem-frank-wolfe-core-weighted-pairwise-step),
produce updates of this kind once the vertices of weight zero are removed.

```{prf:definition} Pivot weights
:label: def-frank-wolfe-pivoting-pivot
:nonumber:

The pivot weights are $\lambda_k = \beta_v + \theta^\star$ and
$\lambda_i = \mu_i + \theta^\star r_i$ for $i \ne k$. The new basis $Q$ is $N$ with column $k$
replaced by $\tilde v$.
```

```{prf:definition} Cleanup
:label: def-frank-wolfe-pivoting-cleanup
:nonumber:

Given a column $\ell$ with $Q_{n+1,\ell} \ne 0$, the cleanup adds column $\ell$ to every vertex
column of $Q$ with weight zero.
```

```{prf:proposition} The cleanup without a new point
:label: prop-frank-wolfe-pivoting-cleanup
:enumerator: 4.1

Let $(N, \lambda')$ be a state, and let the update use only active points. Then the weights $\mu$
and the cleaned-up basis form a state for $y$, whose active set is contained in $T$.
```

```{prf:proposition} The cleanup with a new point (corrected)
:label: prop-frank-wolfe-pivoting-pivot
:enumerator: 4.1

Let $(N, \lambda')$ be a state with active set $S$, and let the update add one new point $v$. Then
the pivot weights and the cleaned-up basis form a state for $y$. Its active set is contained in
$T \cup S$, and in $T$ if no active point was dropped, $S \subseteq T$.
```

```{prf:lemma} The pivot exists
:label: lem-frank-wolfe-pivoting-exists
:nonumber:

In a state, $Nr = -\tilde v$ has a solution, every solution has a negative entry, so a ratio index
exists, and every invertible basis has a column with nonzero row $n+1$.
```

In a state, $N\mu + \beta_v \tilde v = \tilde y$. The pivot weights satisfy
$\lambda[k \mapsto 0] - \lambda_k r = \mu - \beta_v r$, and the replacement $Q$ of column $k$ by
$\tilde v = -Nr$ has the kernel identity $Qc = N(c[k \mapsto 0] - c_k r)$, so
$Q\lambda = N\mu + \beta_v \tilde v = \tilde y$ and $Q$ is invertible because $r_k \ne 0$. The ratio
test makes the weights nonnegative. Row $n+2$ of $Nr = -\tilde v$ has nonnegative coefficients at
least one and value $-1$, so $r$ has a negative entry. The cleanup adds a column outside the merged
ones, which keeps the basis invertible and removes the zero-weight vertex columns.

:::{admonition} Errata
:class: warning

- Line 11 of Algorithm 5 sets the weight of the entering column to $\lambda_k = \theta^\star$, but
  it must be $\mu_{n+3} + \theta^\star = \beta_v + \theta^\star$, the coefficient of $\tilde v$
  after moving from $\mu$ along the direction $(r, 1)$ of the proof. With the printed weights,
  Property 6 of Proposition 4.1 fails (see the first example below).
- Property 4 of Theorem 4.2, $\mathcal{S}^{(t)} \subseteq \mathcal{T}^{(t)}$, fails. The induction
  in its proof needs Assumption 2 of Proposition 4.1 for
  $\mathcal{T}^{(t+1)} \setminus \mathcal{D}^{(t)}$, but the invariant only provides it for the old
  active set: when an update drops active vertices and adds a new one, as a pairwise update with
  $\eta = \alpha_{\mathbf{a}}$ of Algorithm 3 does, the pivot can return a dropped vertex to the
  active set (see the second example below). The other properties of Theorem 4.2 hold, and the new
  active set lies in $\mathcal{T}^{(t+1)} \cup \mathcal{S}^{(t)}$.
:::

```{prf:example} The printed pivot weights
:label: ex-frank-wolfe-pivoting-weights
:nonumber:

For $n = 1$, the initial basis at $x_0 = 0$ and the Frank–Wolfe update to $v = 1$ with step size
$1/2$, the ratio test gives $k = 2$ and $\theta^\star = 0$, and the printed weights
$\lambda = (1/2, 0, 0)$ give $Q\lambda = (0, 0, 1/2) \ne \tilde y = (1/2, 0, 1)$.
```

```{prf:example} The active set leaves the support
:label: ex-frank-wolfe-pivoting-support
:nonumber:

In the unit square, take the state with active set $\{(0,0), (1,1), (1,0)\}$ and weights
$(1/4, 1/4, 1/2)$ reached by Frank–Wolfe steps from $(0,0)$, and the pairwise update that moves all
weight from $(1,0)$ to $(0,1)$. Then $r = (-1, -1, 0, 1)$ and $\theta^\star = 1/4$, so the column of
$(1,0)$ receives the weight $1/4$, although $(1,0)$ is not in the support $T$ of the update.
```

## The pivoting meta algorithm

```{prf:definition} Initial basis
:label: def-frank-wolfe-pivoting-initial
:nonumber:

The initial basis at $x_0$ is $(\tilde x_0, D_n)$ with
$D_n = \begin{pmatrix} I_n & 0 \\ \mathbf{1}^\top & 1 \\ \mathbf{1}^\top & 1 \end{pmatrix}$.
```

```{prf:definition} Runs of the pivoting meta algorithm
:label: def-frank-wolfe-pivoting-run
:nonumber:

A run starts from the initial basis with weight one on $\tilde x_0$. In iteration $t$ the underlying
algorithm produces weights $\beta^{(t)}$, positive exactly on $T^{(t)}$, representing $x^{(t+1)}$,
and either uses only active points or adds one new point; the cleanup of Proposition 4.1 then
produces the next state.
```

```{prf:theorem} Properties of the pivoting meta algorithm (corrected)
:label: thm-frank-wolfe-pivoting-properties
:enumerator: 4.2

Along every run, $(M^{(t)}, \lambda^{(t)})$ is a state for $x^{(t)}$, the active set has at most
$n + 1$ points, and the active set after iteration $t$ lies in $T^{(t)}$ together with the active
set before it.
```

The initial basis is invertible: in $(\tilde x_0, D_n) c = 0$, the difference of the last two rows
gives $c_1 = 0$, the first $n$ rows the next $n$ entries, and row $n+1$ the last. An invertible
basis has a column with nonzero row $n+1$, so at most $n + 1$ columns are vertex columns.

```{prf:corollary} Runs keep weighted active sets
:label: cor-frank-wolfe-pivoting-weighted
:nonumber:

If a run starts at a point of a finite set $V$ and every update uses points of $V$ only, then every
state of the run is a weighted active set over $V$ with positive weights and at most $n + 1$ points.
```

```{prf:proof} of [](#cor-frank-wolfe-pivoting-weighted)
:nonumber:

The only vertex column of the initial basis is $\tilde x_0$, so the first active set is
$\{x_0\} \subseteq V$. By [](#thm-frank-wolfe-pivoting-properties) each new active set lies in the
support of the update together with the previous active set, so every active set lies in $V$, and
[](#prop-frank-wolfe-pivoting-representation) applies.
```

## The size of the active set

```{prf:theorem} Active set size and dimension
:label: thm-frank-wolfe-pivoting-dimension
:enumerator: 5.1

In a state, the active points are affinely independent. Hence if they lie in a set $C^\star$, there
are at most $\dim C^\star + 1$ of them; in particular at most $\dim C + 1$ for the feasible region
$C$ (Corollary 5.2).
```

The lifts of the active points are distinct columns of an invertible matrix, hence linearly
independent, and a vanishing affine combination of the points lifts to a vanishing linear
combination of their lifts.

## Pairwise updates

```{prf:observation} Pairwise updates
:label: obs-frank-wolfe-pivoting-pairwise
:nonumber:

For $\eta \ne 1$, the pairwise update $x + \eta(v - a)$ is the away update
$y = x + \frac{\eta}{1 - \eta}(x - a)$ followed by the Frank–Wolfe update $y + \eta(v - y)$.
```

## Active set identification for blended pairwise steps

Combined with an active set identification property of the underlying algorithm, Theorem 5.1 bounds
the active set eventually by the dimension of the optimal face. Appendix C establishes this property
for the blended pairwise algorithm over the probability simplex, where the vertices are the
coordinates and the active set is the support. The multiplier of coordinate $i$ at $x$ is
$\lambda_i(x) = \langle \nabla f(x), e_i - x \rangle$; a stationary point $x^\star$ has all
multipliers nonnegative, and $J$ collects the coordinates with positive multiplier at $x^\star$ that
are positive at the current iterate.

```{prf:definition} Multipliers
:label: def-frank-wolfe-pivoting-multiplier
:nonumber:

For a gradient $g$ at $x$ in the simplex, the multiplier of coordinate $i$ is
$\lambda_i = g_i - \langle g, x \rangle$.
```

```{prf:definition} Blended pairwise step over the simplex
:label: def-frank-wolfe-pivoting-bpfw
:nonumber:

The away vertex $a$ and the local Frank–Wolfe vertex $w$ maximize and minimize $g$ over the support
of $x$, and the Frank–Wolfe vertex $v$ minimizes $g$. If
$\langle g, v - x \rangle \ge \langle g, w - a \rangle$, the step moves weight $\eta \le x_a$ from
$a$ to $w$, with $\eta \ge \min(x_a, \langle g, a - w \rangle/(2L))$ (Assumption 1); otherwise it is
a Frank–Wolfe step towards $v$ with a step size $\eta \in [0, 1]$.
```

```{prf:definition} The coordinates to be dropped
:label: def-frank-wolfe-pivoting-ident
:nonumber:

$J(y)$ is the set of coordinates $i$ with $\lambda_i(x^\star) \gt 0$ and $y_i \gt 0$.
```

```{prf:lemma} Step multipliers
:label: lem-frank-wolfe-pivoting-step
:enumerator: 9.1

The step is pairwise exactly when $\lambda_a - \lambda_w \ge -\lambda_v$, the Frank–Wolfe gap. A
coordinate outside the support with positive multiplier stays zero.
```

```{prf:lemma} Perturbation of the multipliers
:label: lem-frank-wolfe-pivoting-perturbation
:nonumber:

Let $x^\star$ be stationary, let $\|\nabla f(x) - \nabla f(x^\star)\|_1 \le L \|x - x^\star\|_1$,
and let $\delta$ bound the multipliers at $x^\star$ of the coordinates outside
$O = \{i : \lambda_i(x^\star) \gt 0, x_i = 0\}$. Then
$|\lambda_i(x) - \lambda_i(x^\star)| \le \|x - x^\star\|_1 (L + \delta/2)$ for all $i$ (Lemma 3.1 of
Bomze, Rinaldi and Zeffiro).
```

The gradient part is $\langle \nabla f(x) - \nabla f(x^\star), e_i - x \rangle$, at most
$L\|x - x^\star\|_1$ by Hölder's inequality; the rest is
$\sum_j \lambda_j(x^\star)(x^\star_j - x_j)$, because the multipliers at $x$ average to zero, and it
is at most $\delta$ times the positive part $\|x - x^\star\|_1/2$, because complementary slackness
makes the terms in $O$ vanish.

```{prf:lemma} Bounds on the multipliers
:label: lem-frank-wolfe-pivoting-bounds
:enumerator: 9.2

If moreover $\|x - x^\star\|_1 \lt h$, then $\lambda_i(x) \lt h(L + \delta/2)$ whenever
$\lambda_i(x^\star) = 0$, and $\lambda_j(x) \gt \delta_{\min} - h(L + \delta/2)$ whenever
$\lambda_j(x^\star) \ge \delta_{\min}$.
```

```{prf:theorem} Identification by blended pairwise steps
:label: thm-frank-wolfe-pivoting-identification
:enumerator: 9.3

Let $x^\star$ be stationary, let the gradient be $L$-Lipschitz in the $\ell^1$ norms, let
$\delta_{\min} \gt 0$ bound the positive multipliers at $x^\star$ from below and $\delta$ bound the
multipliers at $x^\star$ outside $O$ from above. If
$\|x - x^\star\|_1 \lt h^\star = \delta_{\min}/(3L + \max(\delta, \delta_{\min}))$, then one
iteration of the blended pairwise algorithm from $x$ gives $|J^{+}| \le \max(0, |J| - 1)$.
```

If $J$ is empty, every coordinate with positive multiplier at $x^\star$ has positive multiplier at
$x$, because the support of $x$ lies in the coordinates with zero multiplier at $x^\star$, so it
stays zero. Otherwise the coordinates of $J$ are at most $\|x - x^\star\|_1/2$, so the support also
contains coordinates with zero multiplier at $x^\star$. Since
$g_j - g_i \ge \delta_{\min} - L\|x - x^\star\|_1 \gt 0$ for such $i$ and $j \in J$, the away vertex
lies in $J$ and the local Frank–Wolfe vertex does not. The pairwise step is chosen because
$g_a - g_w \ge \delta_{\min} - L\|x - x^\star\|_1$ exceeds the Frank–Wolfe gap, which is at most
$\|x - x^\star\|_1(L + \delta/2)$, and Assumption 1 forces $\eta = x_a$, so $a$ leaves $J$.

## Blended pairwise conditional gradients over the simplex

Algorithm 7 of the paper, the blended pairwise algorithm with line search, is blended pairwise
conditional gradients [@tsuji2021sparser], formalized for any finite vertex set in
[Blended pairwise conditional gradients: BPCG and LazyBPCG](../blended-pairwise-conditional-gradients/index.md)
([](#def-blended-pairwise-conditional-gradients-step) and
[](#def-blended-pairwise-conditional-gradients-run)), and the paper states Theorem 9.3 for this
algorithm. Over the probability simplex the vertices are the unit vectors $e_1, \ldots, e_n$, a
weighted active set with positive weights is the support of the iterate with the coordinates as
weights, and the gradient has the coordinates $g_i = \langle \nabla f(x), e_i \rangle$.

```{prf:definition} Gradients that are Lipschitz in the ℓ¹ norms
:label: def-frank-wolfe-pivoting-l1
:nonumber:

The gradient of $f$ is $L$-Lipschitz in the $\ell^1$ norms on the simplex if
$\|\nabla f(y) - \nabla f(z)\|_1 \le L \|y - z\|_1$ for all $y$ and $z$ in the simplex.
```

```{prf:theorem} BPCG makes blended pairwise steps
:label: thm-frank-wolfe-pivoting-bpcg
:nonumber:

Let $f$ be differentiable on the simplex, with gradient $L$-Lipschitz in the $\ell^1$ norms there
for some $L \gt 0$, and let $(x, S, \lambda)$ be a weighted active set over
$\{e_1, \ldots, e_n\}$ with positive weights. Every step of BPCG from $x$, with an away vertex and a
local Frank–Wolfe vertex of $S$ and a Frank–Wolfe vertex, is a blended pairwise step for the
gradient at $x$ ([](#def-frank-wolfe-pivoting-bpfw)). In particular, exact line search satisfies
Assumption 1.
```

```{prf:proof} of [](#thm-frank-wolfe-pivoting-bpcg)
:nonumber:

The weight of $e_i$ is $x_i$, so $S$ consists of the unit vectors of the support, and the vertices
and the branch are selected as in the blended pairwise step: $\langle g, x - v \rangle \le
\langle g, a - w \rangle$ is $\langle g, v - x \rangle \ge \langle g, w - a \rangle$. A Frank–Wolfe
step of BPCG is a Frank–Wolfe step. In a pairwise step, let $\eta \lt x_a$ minimize
$\varphi(\sigma) = f(x + \sigma (e_w - e_a))$ on $[0, x_a]$ and put $y = x + \eta (e_w - e_a)$.
Since $\varphi$ does not decrease to the right of $\eta$,
$\langle \nabla f(y), e_w - e_a \rangle \ge 0$. The two coordinates of
$\nabla f(y) - \nabla f(x)$ in this pairing are together at most
$\|\nabla f(y) - \nabla f(x)\|_1 \le L \|y - x\|_1 = 2L\eta$, so $0 \le g_w - g_a + 2L\eta$,
that is, $\eta \ge \langle g, a - w \rangle/(2L)$.
```

```{prf:corollary} Identification by BPCG
:label: cor-frank-wolfe-pivoting-bpcg-identification
:nonumber:

Under the hypotheses of [](#thm-frank-wolfe-pivoting-identification), with $f$ differentiable on the
simplex and its gradient $L$-Lipschitz in the $\ell^1$ norms there, every iterate $x_t$ of a run of
BPCG over the simplex with $\|x_t - x^\star\|_1 \lt h^\star$ satisfies
$|J(x_{t+1})| \le \max(0, |J(x_t)| - 1)$. This is Theorem 9.3 as the paper states it, for
Algorithm 7 with line search.
```

```{prf:proof} of [](#cor-frank-wolfe-pivoting-bpcg-identification)
:nonumber:

The weights of a run stay positive. A pairwise step keeps the weight of the away vertex positive
unless it drops the vertex. A Frank–Wolfe step of BPCG has
$\langle g, x - v \rangle \gt \langle g, a - w \rangle \ge 0$, so the step size of exact line
search is positive. Every iterate is a weighted active set over the unit vectors
([](#lem-frank-wolfe-core-weighted-fw-step) and [](#lem-frank-wolfe-core-weighted-pairwise-step)),
so every step is a blended pairwise step by [](#thm-frank-wolfe-pivoting-bpcg), and
[](#thm-frank-wolfe-pivoting-identification) applies.
```

:::{note}
**Differences from the paper.**

- States are formalized through the columns of the basis: the weights live on the columns, and the
  active set and its weights are read off the vertex columns, instead of weight vectors indexed by
  all vertices of the feasible region. Nothing requires the points to be vertices.
- The cleanup is stated for given pivot data: a solution of $Nr = -\tilde v$ (the paper's
  $r = -N^{-1}\tilde v$), a ratio index and a merge column with their defining properties; their
  existence is a separate lemma. The two branches of Algorithm 5 are two statements.
- Proposition 4.1 is stated with the invariant of Theorem 4.2 as hypothesis instead of the
  Assumptions 1–3, which do not survive dropped vertices (see the errata).
- The convex-combination-agnostic properties, Theorems 3.2–3.4 and the second half of Theorem 4.2,
  are statements about proofs and are not formalized.
- In Appendix C the gradient is $L$-Lipschitz in the $\ell^1$ norm on both sides, the convention
  under which Lemma 3.1 of Bomze, Rinaldi and Zeffiro holds, and Assumption 1 is part of the step.
  For exact line search, as in Algorithm 7, Assumption 1 follows from this convention with the same
  $L$ ([](#thm-frank-wolfe-pivoting-bpcg)); the paper refers to Remark 4.4 of Bomze, Rinaldi and
  Zeffiro for this. $\delta_{\min}$ and $\delta$ are any lower and upper bounds for the respective
  multipliers.
- The proof of Theorem 9.3 does not check that the blended pairwise algorithm takes a pairwise step
  within the radius $h^\star$; a Frank–Wolfe step with $\eta \lt 1$ would leave $J$ unchanged. The
  formal proof adds this: $g_a - g_w \ge \delta_{\min} - L\|x - x^\star\|_1$, with $a$ and $w$ in
  one $\ell^1$ norm, against a Frank–Wolfe gap of at most $\|x - x^\star\|_1(L + \delta/2)$.
:::

## Coverage

This entry covers Proposition 4.1 (corrected), Theorem 4.2 (corrected), Theorem 5.1, Corollary 5.2,
the decomposition of pairwise updates in Section 3.1, Lemmas 9.1 and 9.2, Theorem 9.3 for steps with
Assumption 1 and, through the entry on BPCG, for Algorithm 7 with line search, and Lemma 3.1 of
Bomze, Rinaldi and Zeffiro. Not covered are the convex-combination-agnostic properties (Theorems
3.2–3.4), the finite identification of the optimal face (Theorems 5.3 and 9.4, Corollary 5.4), which
rest on further results of Bomze, Rinaldi and Zeffiro, and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWPivoting/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-pivoting.md
```
