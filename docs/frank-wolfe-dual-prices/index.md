---
title: "Dual prices for Frank–Wolfe algorithms [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-dual-prices.md
```

:::{note}
This entry formalizes the note *Dual Prices for Frank–Wolfe Algorithms* by Gábor Braun and Sebastian
Pokutta [@braun2021dual]: dual prices as certificates (2.1), the Frank–Wolfe gap as a
complementarity gap (2.2), and the sensitivity of the optimal value to the right-hand side
(Observation 2.1), together with the paper's argument for the feasibility of the translated point;
numbers refer to the arXiv version.
:::

Frank–Wolfe algorithms access the feasible region $P$ only through a linear minimization oracle.
Over a polytope $P = \{z : Az \le b\}$ such an oracle is a linear program solver, and solvers
certify optimality with dual prices: for a minimizer $v$ of $\min_{z \in P} cz$, multipliers
$\lambda \ge 0$ with $c = -\lambda A$ and $cv = -\lambda b$. For linear programs, dual prices are
the rate of change of the optimal value under changes of $b$. The note observes that the dual prices
of the linear subproblem at an approximately optimal point $x$ of a smooth convex problem keep this
meaning, with an additive error of the Frank–Wolfe gap at $x$ and a smoothness term. So a
Frank–Wolfe algorithm provides sensitivity information at no extra cost.

Throughout, $E$ is a real normed space, the rows $a_i$ of $A$ are continuous linear functionals, and
$b \in \mathbb{R}^m$. Gradients are the derivatives $\nabla f(x) = f'(x)$, linear functionals on
$E$, and the norm is arbitrary.

## Dual prices

```{prf:definition} Polyhedra
:label: def-frank-wolfe-dual-prices-poly
:nonumber:

For $a_1, \dots, a_m$ and $b \in \mathbb{R}^m$, the polyhedron is
$\{z : Az \le b\} = \{z \in E : a_i z \le b_i \text{ for all } i\}$.
```

```{prf:definition} Frank–Wolfe vertices
:label: def-frank-wolfe-dual-prices-fw-vertex
:nonumber:

A *Frank–Wolfe vertex* for a linear functional $g$ over $P$ is a minimizer $v \in P$ of $g$ on $P$,
an answer of the linear minimization oracle at $g$.
```

```{prf:definition} Dual prices
:label: def-frank-wolfe-dual-prices-dual-price
:nonumber:

Multipliers $\lambda \in \mathbb{R}^m$ are *dual prices* for $v$ and the linear functional $g$ over
$\{z : Az \le b\}$ if, as in (2.1),

$$
\lambda \ge 0, \qquad g = -\lambda A = -\sum_i \lambda_i a_i, \qquad g v = -\lambda b .
$$
```

By strong duality of linear programming, a point $v \in P$ minimizes $g$ over $P$ if and only if
dual prices exist. The formalization uses the easy direction, which needs no linear programming:

```{prf:proposition} Dual prices certify optimality
:label: prop-frank-wolfe-dual-prices-certificate
:nonumber:

Let $v \in P = \{z : Az \le b\}$, $\lambda \ge 0$ and $g = -\lambda A$. Then $gv = -\lambda b$ if
and only if $a_i v = b_i$ whenever $\lambda_i > 0$ (complementary slackness). In this case $v$ is a
Frank–Wolfe vertex for $g$ over $P$.
```

Both statements come from $gz = -\sum_i \lambda_i a_i z \ge -\sum_i \lambda_i b_i$ for $z \in P$,
with equality exactly when every term $\lambda_i(b_i - a_i z) \ge 0$ vanishes.

```{prf:proposition} The Frank–Wolfe gap is the complementarity gap
:label: prop-frank-wolfe-dual-prices-gap
:nonumber:

If $\lambda$ are dual prices for $v$ and $g$, then $g(x - v) = \lambda(b - Ax)$ for every $x$, as in
(2.2).
```

Indeed $g(x - v) = -\lambda Ax + \lambda b$. For $g = \nabla f(x)$ the left-hand side is the
Frank–Wolfe gap at $x$, the usual stopping criterion of Frank–Wolfe algorithms and an upper bound on
the primal gap.

## Sensitivity in the right-hand side

Change $b$ to $b'$, with $P' = \{z : Az \le b'\}$, and let $v$ and $v'$ be Frank–Wolfe vertices at
$x$ over $P$ and $P'$. The point $x' = x - v + v'$ moves $x$ along with the vertex.

```{prf:observation} Dual prices for approximately optimal solutions
:label: obs-frank-wolfe-dual-prices-sensitivity
:enumerator: 2.1

Let $f$ be convex and $L$-smooth on a convex set $D$ containing $P$ and $P'$, let $x \in P$ with $f$
differentiable at $x$, let $v$ and $v'$ be Frank–Wolfe vertices for $\nabla f(x)$ over $P$ and $P'$,
and assume $x' = x - v + v' \in P'$. Then

$$
f(x) - \nabla f(x)(x - v) \le \min_{z \in P} f(z) \le f(x),
$$

$$
\begin{aligned}
f(x) - \nabla f(x)(x - v) + \nabla f(x)(v' - v) &\le \min_{z \in P'} f(z) \le f(x') \\
  &\le f(x) + \nabla f(x)(v' - v) + \frac{L}{2}\|v' - v\|^2 .
\end{aligned}
$$

If $\lambda$ are dual prices both for $v$ over $P$ and for $v'$ over $P'$, then
$\nabla f(x)(v' - v) = \lambda(b - b')$, so the optimal value over $P'$ lies between
$f(x) - \nabla f(x)(x - v) + \lambda(b - b')$ and $f(x) + \lambda(b - b') + L\|v' - v\|^2/2$.
```

For $z \in P'$, convexity gives $f(z) \ge f(x) + \nabla f(x)(z - x)$, and
$\nabla f(x) z \ge \nabla f(x) v'$; the point $x$ need not lie in $P'$. The upper bound is
smoothness along $x' - x = v' - v$, and the dual prices give
$\nabla f(x)(v' - v) = -\lambda b' + \lambda b$. So the dual prices are the rate of change of the
optimal value, up to the Frank–Wolfe gap $\nabla f(x)(x - v)$ at $x$, which vanishes at optimal
solutions, and the error $L\|v' - v\|^2/2$ from the nonlinearity of $f$.

The paper argues that the assumption $x' \in P'$ holds when $x$ is close to an optimal solution and
$b'$ is close to $b$: then every constraint tight at $x$ is tight at $v$, and the slack constraints
at $x$ absorb the small changes. The computation behind this is the following.

```{prf:lemma} Feasibility of the translated point
:label: lem-frank-wolfe-dual-prices-translate
:nonumber:

Let $x \in P$ and $v' \in P'$. If $a_i v = b_i$ whenever $a_i x = b_i$, and
$|b'_i - b_i| + \|a_i\|\,\|v' - v\| \le b_i - a_i x$ whenever $a_i x < b_i$, then
$x - v + v' \in P'$.
```

For a tight constraint, $a_i(x - v + v') = b_i - b_i + a_i v' \le b'_i$. For a slack one,
$a_i(x - v + v') \le a_i x + \|a_i\|\,\|v' - v\| \le b_i - |b'_i - b_i| \le b'_i$.

:::{note}
**Differences from the paper.**
- The feasible regions are polyhedra $\{z : Az \le b\}$ in a real normed space, with any norm, and
  need not be bounded; the Frank–Wolfe vertices are assumed to exist.
- Dual prices are defined by the conditions (2.1). The formalization proves that they certify
  optimality and the equivalence with complementary slackness; the existence of dual prices for
  every minimizer, the strong duality of linear programming that the paper recalls, is not
  formalized.
- In Observation 2.1 the bounds on $\min_{z \in P} f(z)$ and $\min_{z \in P'} f(z)$ are stated as
  bounds on $f(z)$ for all $z$ in the polyhedron, so the minima need not be attained. Convexity and
  smoothness are assumed on $D$ as in the paper, and the proof uses them only at $x$.
- The paper's discussion of when $x' \in P'$ holds is informal. The lemma above makes its
  computation precise; the claim that the constraints tight at $x$ are tight at $v$ when $x$ is
  close to an optimal solution is not formalized.
:::

## Coverage

This entry covers (2.1) in the direction that dual prices certify optimality, with complementary
slackness, (2.2), Observation 2.1 with (2.3), (2.4) and (2.5), and the feasibility computation for
the translated point. Not covered are the strong duality of linear programming and the optimality
conditions it gives, which the paper recalls, and the informal argument that the constraints tight
at $x$ are tight at $v$ near an optimal solution.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWDualPrices/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-dual-prices.md
```
