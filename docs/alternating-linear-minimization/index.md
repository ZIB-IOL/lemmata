---
title: "Alternating linear minimization [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/alternating-linear-minimization.md
```

:::{note}
This entry formalizes results of the paper *Alternating Linear Minimization: Revisiting von
Neumann's alternating projections* by Gábor Braun, Sebastian Pokutta and Robert Weismantel
[@braun2022alternating]: von Neumann's alternating projections with an explicit rate (Proposition
2.1), alternating linear minimizations with the agnostic step-size rule (Proposition 4.1 and
Corollaries 4.3 and 4.4), and the exact recovery for polytopes (Observation 4.6 and Remark 4.7);
numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Proposition 2.1.** With $d=z-\Pi_P(z)$ as defined in the paper, the limit points satisfy
$x-y=-d$, as in the proof, not $x-y=d$. The formal result says that the limits form a pair
of minimal distance ([](#prop-alternating-linear-minimization-pocs-convergence));
[](#lem-alternating-linear-minimization-distance-vector) then fixes their difference.
:::

Given two convex sets $P$ and $Q$, find a point in $P \cap Q$, or, if there is none, two points of
minimal distance. Von Neumann's answer from 1933 is to project alternately onto $P$ and onto $Q$.
This needs projections, which are often expensive. Alternating linear minimizations (ALM) replace
each projection by a single Frank–Wolfe step for $\|x - y\|^2$ in one of the two blocks, which needs
only a linear minimization oracle, and keep the $O(1/t)$ rate of von Neumann's method. On the way,
the iterates certify that $P$ and $Q$ are disjoint, and for polytopes they lead to an exact point of
$P \cap Q$.

Throughout, $P$ and $Q$ are convex subsets of a real inner product space, $D_P$ and $D_Q$ are their
diameters, and runs are predicates: every choice of nearest points and every answer of the oracles
is allowed.

## Alternating projections

```{prf:definition} Alternating projections
:label: def-alternating-linear-minimization-pocs
:nonumber:

A point $p$ is a *projection* of $z$ onto $P$ if $p \in P$ and $\|z - p\| \le \|z - q\|$ for all
$q \in P$. A *run of alternating projections* (Algorithm 1) from $y_0$ consists of points $x_{t+1}$,
a projection of $y_t$ onto $P$, and $y_{t+1}$, a projection of $x_{t+1}$ onto $Q$, for all
$t \ge 0$.
```

```{prf:definition} Pairs of minimal distance
:label: def-alternating-linear-minimization-min-pair
:nonumber:

Points $z_1 \in P$ and $z_2 \in Q$ form a *pair of minimal distance* if
$\|z_1 - z_2\| \le \|x - y\|$ for all $x \in P$ and $y \in Q$.
```

Everything rests on one inequality for projections. A projection $p$ of $z$ onto a convex set
satisfies $\langle z - p, q - p\rangle \le 0$ for all $q \in P$, since moving from $p$ towards $q$
does not get closer to $z$.

```{prf:lemma} The projection inequality
:label: lem-alternating-linear-minimization-projection
:nonumber:

Let $P$ be convex, $p$ a projection of $x$ and $q$ a projection of $y$ onto $P$. Then

$$
\|p - q\|^2 + \|(x - p) - (y - q)\|^2 \le \|x - y\|^2 .
$$
```

Write $x - y = (p - q) + ((x - p) - (y - q))$ and expand. The cross term

$$
\langle p - q, (x - p) - (y - q)\rangle = -\langle x - p, q - p\rangle - \langle y - q, p - q\rangle
$$

is nonnegative by the inequality for both projections.

In a pair $(z_1, z_2)$ of minimal distance, $z_1$ is a projection of $z_2$ onto $P$ and $z_2$ one of
$z_1$ onto $Q$. Splitting $x - y = (x - z_1) + (z_1 - z_2) + (z_2 - y)$ gives the next lemma.

```{prf:lemma} The distance vector
:label: lem-alternating-linear-minimization-distance-vector
:nonumber:

Let $P$ and $Q$ be convex and $(z_1, z_2)$ a pair of minimal distance. Then
$\langle x - y, z_1 - z_2\rangle \ge \|z_1 - z_2\|^2$ for all $x \in P$ and $y \in Q$, and every
pair $(w_1, w_2)$ of minimal distance has $w_1 - w_2 = z_1 - z_2$.
```

For the second part, $\|w_1 - w_2\| = \|z_1 - z_2\|$, and the first part gives
$\|(w_1 - w_2) - (z_1 - z_2)\|^2 \le 0$. So the *distance vector* $d = z_2 - z_1$ does not depend on
the pair.

```{prf:proposition} The rate of alternating projections
:label: prop-alternating-linear-minimization-pocs-rate
:enumerator: 2.1

Let $P$ and $Q$ be convex, $(z_1, z_2)$ a pair of minimal distance and $d = z_2 - z_1$. Every run of
alternating projections satisfies, for every $T$,

$$
\sum_{t=0}^{T-1} \Big(\|y_t - x_{t+1} - d\|^2 + \|x_{t+1} - y_{t+1} + d\|^2\Big)
  \le \|y_0 - z_2\|^2 .
$$
```

The projection inequality for $Q$, applied to $x_{t+1}$ and $z_1$, bounds the second summand by
$\|x_{t+1} - z_1\|^2 - \|y_{t+1} - z_2\|^2$, and the one for $P$, applied to $y_t$ and $z_2$, bounds
the first by $\|y_t - z_2\|^2 - \|x_{t+1} - z_1\|^2$. The sum telescopes to
$\|y_0 - z_2\|^2 - \|y_T - z_2\|^2$. Dividing by $T$ gives the rate
$\operatorname{dist}(y_0, Q_{\min})^2/T$ of the paper for the average and hence for the best
iterate.

```{prf:proposition} Convergence of alternating projections
:label: prop-alternating-linear-minimization-pocs-convergence
:enumerator: 2.1

Let $P$ and $Q$ be compact and convex. The iterates of every run of alternating projections
converge, $x_t \to \bar x$ and $y_t \to \bar y$, to a pair $(\bar x, \bar y)$ of minimal distance.
```

The summands of the rate tend to zero, so $y_t - x_{t+1} \to d$. A limit point $\bar y \in Q$ of the
$y_t$ gives the limit point $\bar x = \bar y - d \in P$ of the $x_t$, and
$\|\bar x - \bar y\| = \|d\|$, so $(\bar x, \bar y)$ has minimal distance. The two half-step
estimates for this pair give $\|y_{t+1} - \bar y\| \le \|x_{t+1} - \bar x\| \le \|y_t - \bar y\|$.
So $\|y_t - \bar y\|$ decreases, and along a subsequence it tends to zero, hence everywhere.

```{prf:proposition} Alternating projections for intersecting sets
:label: prop-alternating-linear-minimization-pocs-intersect
:enumerator: 2.1

Let $P$ and $Q$ be convex and $z \in P \cap Q$. Every run of alternating projections satisfies
$\|x_T - y_T\|^2 \le \|y_0 - z\|^2/T$ for all $T \ge 1$.
```

Here $d = 0$. From $t = 1$ on, projections only decrease the distance:
$\|x_{t+1} - y_{t+1}\| \le \|x_{t+1} - y_t\| \le \|x_t - y_t\|$. So each of the $T$ summands of the
rate is at least $\|x_T - y_T\|^2$.

## Alternating linear minimizations

```{prf:definition} Alternating linear minimizations
:label: def-alternating-linear-minimization-alm
:nonumber:

A *run of ALM* (Algorithm 3) with step sizes $\gamma_t$ starts at $x_0 \in P$ and $y_0 \in Q$ and
alternates two Frank–Wolfe steps for $\|x - y\|^2$:

$$
\begin{aligned}
u_t &\in \operatorname{argmin}_{x \in P} \langle x_t - y_t, x\rangle, &
x_{t+1} &= x_t + \gamma_t(u_t - x_t), \\
v_t &\in \operatorname{argmin}_{y \in Q} \langle y_t - x_{t+1}, y\rangle, &
y_{t+1} &= y_t + \gamma_t(v_t - y_t).
\end{aligned}
$$

The agnostic step-size rule is $\gamma_t = 2/(t + 2)$.
```

The paper derives the rate of ALM from the convergence theorems of cyclic block-coordinate
conditional gradients (Theorems 3.1 and 3.2, due to Beck, Pauwels and Sabach). For the objective
$\|x - y\|^2$ one round can be analyzed directly, and the second oracle call, made at the updated
point $x_{t+1}$, costs only a second-order term.

```{prf:lemma} One round of ALM
:label: lem-alternating-linear-minimization-one-round
:nonumber:

Let $P$ and $Q$ be bounded and convex and $\gamma_t \in [0, 1]$. Every run of ALM satisfies, for all
$p \in P$, $q \in Q$ and $t \ge 0$,

$$
\|x_{t+1} - y_{t+1}\|^2 \le \|x_t - y_t\|^2
  - 2\gamma_t \langle x_t - y_t, (x_t - y_t) - (p - q)\rangle + \gamma_t^2 (D_P + D_Q)^2 .
$$
```

With $a = x_t - y_t$, $\Delta_u = u_t - x_t$ and $\Delta_v = v_t - y_t$, the round gives
$a' = a + \gamma_t(\Delta_u - \Delta_v)$. The oracle of $P$ gives
$\langle a, \Delta_u\rangle \le \langle a, p - x_t\rangle$. The oracle of $Q$ is asked at
$-(a + \gamma_t\Delta_u)$ and gives

$$
\langle a, \Delta_v\rangle \ge \langle a, q - y_t\rangle + \gamma_t\langle \Delta_u, q - y_t\rangle
  - \gamma_t\langle \Delta_u, \Delta_v\rangle .
$$

In the expansion of $\|a'\|^2$ the term $-2\gamma_t^2\langle \Delta_u, \Delta_v\rangle$ cancels,
which leaves

$$
\gamma_t^2\big(\|\Delta_u\|^2 + \|\Delta_v\|^2 - 2\langle \Delta_u, q - y_t\rangle\big)
  \le \gamma_t^2(D_P + D_Q)^2 .
$$

```{prf:proposition} The primal bound of ALM
:label: prop-alternating-linear-minimization-rate
:enumerator: 4.1

Let $P$ and $Q$ be bounded and convex. Every run of ALM with $\gamma_t = 2/(t + 2)$ satisfies, for
all $t \ge 1$,

$$
\|x_t - y_t\|^2 \le \operatorname{dist}(P, Q)^2 + \frac{4(D_P + D_Q)^2}{t + 2},
$$

more precisely $\|x_t - y_t\|^2 \le \|p - q\|^2 + 4(D_P + D_Q)^2/(t + 2)$ for all $p \in P$ and
$q \in Q$. The midpoint $z_t = (x_t + y_t)/2$ is within $\|x_t - y_t\|/2$ of $P$ and of $Q$.
```

Since $\langle a, a - (p - q)\rangle \ge (\|a\|^2 - \|p - q\|^2)/2$, the quantity
$h_t = \|x_t - y_t\|^2 - \|p - q\|^2$ satisfies
$h_{t+1} \le (1 - \gamma_t)h_t + \gamma_t^2(D_P + D_Q)^2$, the recursion of Frank–Wolfe, which gives
$h_t \le 4(D_P + D_Q)^2/(t + 2)$.

```{prf:proposition} The dual gap of ALM
:label: prop-alternating-linear-minimization-gap
:enumerator: 4.1

Let $P$ and $Q$ be bounded and convex. For every run of ALM with $\gamma_t = 2/(t + 2)$ and every
$T \ge 1$, some $1 \le \tau \le T$ satisfies

$$
\max_{p \in P, q \in Q} \Big(\|x_\tau - y_\tau\|^2 - \langle x_\tau - y_\tau, p - q\rangle\Big)
  \le \frac{6.75\,(D_P + D_Q)^2}{T + 2} .
$$
```

The left-hand side is half the Frank–Wolfe gap $g_t$ of $\|x - y\|^2$ at $(x_t, y_t)$, and one round
gives $\gamma_t g_t \le h_t - h_{t+1} + \gamma_t^2(D_P + D_Q)^2$ with
$h_t = \|x_t - y_t\|^2 - \operatorname{dist}(P, Q)^2$. Summing over the second half of the run, as
for the gap of Frank–Wolfe (Theorem 4.5 of [The Frank–Wolfe algorithm: a short
introduction](../frank-wolfe-introduction/index.md)), bounds the smallest gap there.

## Certifying disjointness

If $P$ and $Q$ meet, the primal bound with $p = q$ forces
$\|x_t - y_t\|^2 \le 4(D_P + D_Q)^2/(t + 2)$. A larger value certifies disjointness, and if the sets
are disjoint, the distance of the iterates eventually exceeds this threshold.

```{prf:corollary} Certifying that $P \cap Q = \emptyset$
:label: cor-alternating-linear-minimization-disjoint
:enumerator: 4.3

Let $P$ and $Q$ be bounded and convex, and consider a run of ALM with $\gamma_t = 2/(t + 2)$. If
$\|x_t - y_t\|^2 > 4(D_P + D_Q)^2/(t + 2)$ for some $t \ge 1$, then $P$ and $Q$ are disjoint. If all
points of $P$ and $Q$ are at distance at least $\delta > 0$, this holds for every $t \ge 1$ with
$(t + 2)\delta^2 > 4(D_P + D_Q)^2$, that is after about $8(D_P + D_Q)^2/\delta^2$ calls of the
oracles.
```

A certificate that needs no diameters is a separating hyperplane: a direction $a$ with
$\langle a, p - q\rangle$ bounded away from zero on $P \times Q$. The direction $x_t - y_t$ works as
soon as its gap is smaller than $\|x_t - y_t\|^2$.

```{prf:corollary} Certifying $P \cap Q = \emptyset$ without diameters
:label: cor-alternating-linear-minimization-separation
:enumerator: 4.4

Let $P$ and $Q$ be bounded and convex, and consider a run of ALM with $\gamma_t = 2/(t + 2)$. If all
points of $P$ and $Q$ are at distance at least $\delta > 0$, then for every $T \ge 1$ with
$4(T + 2)\delta^2 > 27(D_P + D_Q)^2$ some $1 \le \tau \le T$ and $m > 0$ satisfy
$\langle x_\tau - y_\tau, p - q\rangle \ge m$ for all $p \in P$ and $q \in Q$. If $(z_1, z_2)$ is a
pair of minimal distance with $\delta = \|z_1 - z_2\| > 0$, the same holds at every $t \ge 1$ with
$(t + 2)\delta^4 > 4(D_P + D_Q)^4$.
```

The first part follows from the dual gap:
$\langle x_\tau - y_\tau, p - q\rangle \ge \|x_\tau - y_\tau\|^2 - 6.75(D_P + D_Q)^2/(T + 2)$, and
$\|x_\tau - y_\tau\| \ge \delta$. For the second, the distance vector gives
$\|a_t - d\|^2 \le \|a_t\|^2 - \delta^2 \le 4(D_P + D_Q)^2/(t + 2)$ for $a_t = x_t - y_t$ and
$d = z_1 - z_2$. Then $\langle a_t, p - q\rangle \ge \delta^2 - \|a_t - d\|\,\|(p - q) - d\|$ with
$\|(p - q) - d\| \le D_P + D_Q$.

## Exact recovery for polytopes

For polytopes, approximate answers become exact.

```{prf:observation} Close vertex hulls intersect
:label: obs-alternating-linear-minimization-vertex
:enumerator: 4.6

Let $A$ and $B$ be finite sets. There is $\varepsilon > 0$ such that for all $U \subseteq A$ and
$V \subseteq B$, if some points of $\operatorname{conv}(U)$ and $\operatorname{conv}(V)$ are at
distance less than $\varepsilon$, then
$\operatorname{conv}(U) \cap \operatorname{conv}(V) \neq \emptyset$.
```

Disjoint compact sets have positive distance, and there are only finitely many pairs $(U, V)$; take
the smallest of these distances over the disjoint pairs.

```{prf:remark} Exact recovery by linear programming
:label: rem-alternating-linear-minimization-recovery
:enumerator: 4.7

Let $P = \operatorname{conv}(A)$ and $Q = \operatorname{conv}(B)$ with $A$ and $B$ finite, and let
$\varepsilon$ be as in Observation 4.6. For every run of ALM with $\gamma_t = 2/(t + 2)$ whose
oracles answer points of $A$ and $B$, if $\|x_t - y_t\| < \varepsilon$ for some $t \ge 1$, then the
convex hulls of $u_0, \dots, u_{t-1}$ and of $v_0, \dots, v_{t-1}$ intersect.
```

Since $\gamma_0 = 1$, from $t = 1$ on the iterates $x_t$ and $y_t$ are convex combinations of the
answers so far. A common point of the two hulls is then found by a linear feasibility program in the
weights. If $P$ and $Q$ meet, Proposition 4.1 makes $\|x_t - y_t\| < \varepsilon$ after
$O((D_P + D_Q)^2/\varepsilon^2)$ rounds.

:::{admonition} Stronger than the paper
:class: tip

- **Proposition 4.1 and Corollaries 4.3 and 4.4.** For the step size $2/(t + 2)$ all bounds have
  the constant $(D_P + D_Q)^2$ ([](#prop-alternating-linear-minimization-rate),
  [](#prop-alternating-linear-minimization-gap)), where the paper has
  $(1 + 2\sqrt{2})(D_P^2 + D_Q^2)$. Since $(D_P + D_Q)^2 \le 2 (D_P^2 + D_Q^2)$, the bounds of
  the paper follow.
- **Hypotheses.** The results on ALM hold for bounded convex sets, and the rate of alternating
  projections in Proposition 2.1 for convex sets with a pair of minimal distance
  ([](#prop-alternating-linear-minimization-pocs-rate)), in every real inner product space.
  The paper assumes compact convex sets in $\mathbb{R}^n$.
:::

:::{note}
**Differences from the paper.**
- The setting is a real inner product space. Proposition 2.1 needs convexity for the rate and
  compactness only for convergence, and the results on ALM need bounded convex sets.
- The results on ALM are proved directly from the one-round lemma, which takes the place of Lemma
  4.3 of Beck, Pauwels and Sabach for this objective, rather than through Theorems 3.1 and 3.2. This
  gives the constant $(D_P + D_Q)^2$ in place of the paper's $(1 + 2\sqrt2)(D_P^2 + D_Q^2)$ in all
  bounds. Since $(D_P + D_Q)^2 \le 2(D_P^2 + D_Q^2)$, the paper's bounds for the agnostic rule
  follow. The threshold $t + 2 > 4(D_P + D_Q)^2/\delta^2$ of Corollary 4.3 is the one used in the
  paper's proof.
- Corollaries 4.3 and 4.4 assume a lower bound $\delta$ on the distances of points of $P$ and $Q$,
  which for compact disjoint sets is $\operatorname{dist}(P, Q) > 0$. The certificate of Corollary
  4.4 is a uniform bound $\langle x_\tau - y_\tau, p - q\rangle \ge m > 0$, the paper's strict
  inequality for the minimum over compact sets.
- Remark 4.7 assumes that the oracles answer vertices, that is, points of the finite sets $A$ and
  $B$.
:::

## Coverage

This entry covers Proposition 2.1 with the inequalities (2.1) and (2.2), Proposition 4.1 and
Corollaries 4.3 and 4.4 for the agnostic step-size rule, Observation 4.6 and Remark 4.7. Not covered
are the convergence theorems of cyclic block-coordinate conditional gradients (Theorems 3.1 and
3.2), the short step-size rule in Proposition 4.1 and Corollaries 4.3 and 4.4, the comparison of
Remark 4.2, the adaptive variant (Proposition 4.8), the non-alternating variant of Remark 4.9, and
the computations.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/AltLinMin/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/alternating-linear-minimization.md
```
