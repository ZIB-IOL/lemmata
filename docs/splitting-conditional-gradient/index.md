---
title: Splitting the conditional gradient algorithm [formalization]
numbering:
  headings: false
---

```{include} ../_generated/provenance/splitting-conditional-gradient.md
```

:::{note}
This entry formalizes results of the paper *Splitting the conditional gradient algorithm* by Zev
Woodstock and Sebastian Pokutta [@woodstock2023splitting]: the product-space reformulation behind
the split conditional gradient algorithm (Proposition 2.1, Fact 2.2, equation (1.6)), the penalties
measuring feasibility (Proposition 2.6, Corollary 2.7, Remark 2.8), the behaviour of the penalized
problems as the penalty parameter grows (Lemma 1.3, Lemma 2.10, Propositions 2.11, 2.14 and 2.15,
Corollary 2.12, Example 2.13), and the convergence of the algorithm for convex (Lemmas 3.1 and 3.2,
Theorem 3.3, corrected) and nonconvex objectives (Lemma 3.5, Theorem 3.6); numbers refer to the
arXiv version.
:::

The problem is to minimize a smooth function $f$ over an intersection $\bigcap_{i \in I} C_i$ of
compact convex sets of a real Hilbert space $H$, when only a linear minimization oracle for each
individual set is available: neither projections nor an oracle for the intersection. The split
conditional gradient algorithm moves the problem to the product $H^m$, where the intersection
becomes the diagonal part of the product $\times_{i \in I} C_i$, keeps the product constraint, for
which an oracle is one call per set, and replaces the diagonal constraint by a penalty whose weight
grows over the iterations.

## The product space

Fix weights $\omega_i \gt 0$ with $\sum_{i \in I} \omega_i = 1$ and give $H^m$ the inner product
$\sum_{i \in I} \omega_i \langle x^i, y^i \rangle$. The block average $A$ maps the product to $H$,
and its adjoint repeats a point in every component.

```{prf:definition} Weights
:label: def-splitting-conditional-gradient-weights
:nonumber:

Weights are numbers $\omega_i \gt 0$, $i \in I$, with $\sum_{i \in I} \omega_i = 1$.
```

```{prf:definition} Block average
:label: def-splitting-conditional-gradient-average
:nonumber:

The block average of $x = (x^i)_{i \in I}$ is $Ax = \sum_{i \in I} \omega_i x^i$.
```

```{prf:definition} Weighted norm
:label: def-splitting-conditional-gradient-norm
:nonumber:

The squared norm of the product is $\|x\|^2 = \sum_{i \in I} \omega_i \|x^i\|^2$.
```

```{prf:definition} Diagonal subspace
:label: def-splitting-conditional-gradient-diagonal
:nonumber:

The diagonal subspace $D$ consists of the points $(z, \ldots, z)$ of the product.
```

```{prf:definition} Distance to the diagonal
:label: def-splitting-conditional-gradient-distance
:nonumber:

The squared distance from $x$ to $D$ is
$\operatorname{dist}_D^2(x) = \inf_{z \in H} \sum_{i \in I} \omega_i \|x^i - z\|^2$.
```

```{prf:proposition} Splitting with the diagonal
:label: prop-splitting-conditional-gradient-decomposition
:enumerator: 2.1

A point $(z, \ldots, z)$ lies in $D \cap \times_{i \in I} C_i$ if and only if
$z \in \bigcap_{i \in I} C_i$, and every point of $D \cap \times_{i \in I} C_i$ is of this form.
```

```{prf:observation} Oracles for the product
:label: obs-splitting-conditional-gradient-lmo
:enumerator: 2.2

If $v^i$ minimizes $\langle g^i, \cdot \rangle$ over $C_i$ for every $i$, then $v = (v^i)_{i \in I}$
minimizes $\sum_{i \in I} \omega_i \langle g^i, v^i \rangle$ over the product: one oracle call per
set is an oracle call for the product.
```

```{prf:lemma} The distance to the diagonal
:label: lem-splitting-conditional-gradient-distance
:nonumber:

For every $z \in H$,

$$
\sum_{i \in I} \omega_i \|x^i - z\|^2 = \|Ax - z\|^2 + \sum_{i \in I} \omega_i \|x^i - Ax\|^2 ,
$$

so $\operatorname{dist}_D^2(x) = \sum_{i \in I} \omega_i \|x^i - Ax\|^2$ (equation (1.6)), attained
at the projection $(Ax, \ldots, Ax)$ of $x$ onto $D$.
```

The cross term vanishes because $\sum_{i \in I} \omega_i (x^i - Ax) = 0$; this parallel-axis
identity is used throughout.

## Penalties

The algorithm keeps its iterates in the product and drives their distance to $D$ to zero. A weaker
requirement is that only the average is feasible, which is measured by a second penalty.

```{prf:definition} The penalty d
:label: def-splitting-conditional-gradient-penalty
:nonumber:

The penalty of $x$ is $d(x) = \sum_{i \in I} \omega_i \operatorname{dist}^2(Ax, C_i)$.
```

```{prf:proposition} When the average is feasible
:label: prop-splitting-conditional-gradient-zero
:enumerator: 2.6

For nonempty closed sets, $d(x) = 0$ if and only if $Ax \in \bigcap_{i \in I} C_i$, if and only if
the projection $(Ax, \ldots, Ax)$ of $x$ onto $D$ lies in $\times_{i \in I} C_i$.
```

```{prf:corollary} Comparing the penalties
:label: cor-splitting-conditional-gradient-bounds
:enumerator: 2.7

Let $x \in \times_{i \in I} C_i$ and let $p^i \in C_i$ be the projection of $Ax$ onto $C_i$, that
is, $\langle Ax - p^i, c - p^i \rangle \le 0$ for all $c \in C_i$. Then

$$
d(x) = \operatorname{dist}_D^2(x) - \|x - p\|^2
  + 2 \sum_{i \in I} \omega_i \langle x^i - p^i, Ax - p^i \rangle
$$

with a nonpositive last sum, so $0 \le d(x) \le \operatorname{dist}_D^2(x)$.
```

Componentwise,
$\|Ax - p^i\|^2 = \|x^i - Ax\|^2 - \|x^i - p^i\|^2 + 2\langle x^i - p^i, Ax - p^i \rangle$, and the
inner product is nonpositive because $x^i \in C_i$. So the average can be feasible long before the
iterates reach the diagonal.

```{prf:remark} The distance of the average to the intersection
:label: rem-splitting-conditional-gradient-order
:enumerator: 2.8

If the intersection is nonempty, then
$d(x) \le g(x) = \operatorname{dist}^2(Ax, \bigcap_{i \in I} C_i)$.
```

## From the Minkowski sum to the intersection

The algorithm runs Frank–Wolfe steps on the penalized function over the product, increasing the
penalty parameter between iterations.

```{prf:definition} Penalized function
:label: def-splitting-conditional-gradient-penalized
:nonumber:

For $\lambda \ge 0$, the penalized function is
$F_\lambda(x) = f(Ax) + \lambda \operatorname{dist}_D^2(x)/2$ on the product.
```

```{prf:definition} Minkowski combination
:label: def-splitting-conditional-gradient-minkowski
:nonumber:

The Minkowski combination $\sum_{i \in I} \omega_i C_i$ is the image of the product under $A$.
```

For $\lambda = 0$, minimizing $F_0$ over the product is minimizing $f$ over the Minkowski
combination; as $\lambda \to \infty$, the penalized problems approach the splitting problem.

```{prf:lemma} Regularization paths
:label: lem-splitting-conditional-gradient-path
:enumerator: 1.3

Let $\lambda \ge 0$ and $\Delta \gt 0$. If $x$ minimizes $f + \lambda h$ and $z$ minimizes
$f + (\lambda + \Delta) h$ over the same set, then $f(x) \le f(z)$ and $h(z) \le h(x)$.
```

```{prf:lemma} Monotonicity in the penalty parameter
:label: lem-splitting-conditional-gradient-monotone
:enumerator: 2.10

$F_\lambda = F_{\lambda + \Delta} - \Delta \operatorname{dist}_D^2/2$; in particular
$F_\lambda \le F_{\lambda + \Delta}$ for $\Delta \ge 0$.
```

```{prf:proposition} Sandwiching the penalized problem
:label: prop-splitting-conditional-gradient-sandwich
:enumerator: 2.11

Let $\lambda \ge 0$. For $y \in \bigcap_{i \in I} C_i$, the point $(y, \ldots, y)$ lies in the
product and $F_\lambda(y, \ldots, y) = f(y)$; for $x$ in the product, $Ax$ lies in the Minkowski
combination and $f(Ax) \le F_\lambda(x)$. Hence

$$
\inf_{\bigcap_{i \in I} C_i} f \;\ge\; \inf_{\times_{i \in I} C_i} F_\lambda
\;\ge\; \inf_{\sum_{i \in I} \omega_i C_i} f .
$$
```

```{prf:corollary} The penalized minimizers
:label: cor-splitting-conditional-gradient-minimizers
:enumerator: 2.12

Let $0 \lt \lambda_0 \lt \lambda_1 \lt \cdots$, let $x_t^\star$ minimize $F_{\lambda_t}$ over the
product, and let $z$ minimize $f \circ A$ over the product. Then

$$
\begin{aligned}
&f(Az) \le f(Ax_t^\star) \le f(Ax_{t+1}^\star) \le \inf_{\bigcap_{i \in I} C_i} f
\quad\text{and} \\
&\operatorname{dist}_D^2(x_{t+1}^\star) \le \operatorname{dist}_D^2(x_t^\star)
\le \operatorname{dist}_D^2(z) .
\end{aligned}
$$
```

Both chains follow from Lemma 1.3 with $h = \operatorname{dist}_D^2/2$, the first link of the second
one with $\lambda = 0$.

```{prf:example} The penalty parameters must grow
:label: ex-splitting-conditional-gradient-penalty
:enumerator: 2.13

Let $H = \mathbb{R}$, $f(x) = x^2/2$, $\omega = (1/2, 1/2)$, $C_1 = \{z\}$ and $C_2 = [-z-1, z+1]$
with $z \gt 0$. For every $\lambda \ge 0$, the unique minimizer of $F_\lambda$ over $C_1 \times C_2$
is $(z, (\lambda - 1) z/(1 + \lambda))$, whose average $\lambda z/(1 + \lambda)$ differs from the
solution $z$ of the splitting problem and tends to it as $\lambda \to \infty$.
```

On $C_1 \times C_2$, $F_\lambda(z, s) = ((z + s)^2 + \lambda (z - s)^2)/8$, which exceeds its value
at $s^\star = (\lambda - 1) z/(1 + \lambda)$ by $(1 + \lambda)(s - s^\star)^2/8$.

```{prf:proposition} Convergence of the penalized functions
:label: prop-splitting-conditional-gradient-limit
:enumerator: 2.14

Let $\lambda_t \to \infty$. Then $F_{\lambda_t}(x) = f(Ax)$ for $x \in D$, and
$F_{\lambda_t}(x) \to \infty$ for $x \notin D$. Moreover, along every sequence $x_t \to x$ with
$x \notin D$, the penalties $\lambda_t \operatorname{dist}_D^2(x_t)/2$ tend to $\infty$.
```

The first two statements are the pointwise convergence (i) of the penalized functions to $f \circ A$
plus the indicator of $D$; the third is the half of the epigraphical convergence (ii) that is not
given by constant sequences, and it holds in every Hilbert space because $\operatorname{dist}_D^2$
is continuous and positive off $D$.

```{prf:proposition} Convergence of the optimal values
:label: prop-splitting-conditional-gradient-values
:enumerator: 2.15

Let the sets be compact, let $f$ be continuous and let $\lambda_t \ge 0$ with
$\lambda_t \to \infty$. If $x_t^\star$ minimizes $F_{\lambda_t}$ over the product and $\hat x$
minimizes $f$ over the intersection, then $F_{\lambda_t}(x_t^\star) \to f(\hat x)$.
```

The values are at most $f(\hat x)$ by Proposition 2.11. If they stayed below a level
$a \lt f(\hat x)$ along a subsequence, compactness would give a limit point $\bar x$ of the
minimizers. The bound
$\lambda_t \operatorname{dist}_D^2(x_t^\star)/2 \le f(\hat x) - \min f \circ A$ puts $\bar x$ on the
diagonal, so $A\bar x$ is feasible, and continuity gives $f(A\bar x) \le a \lt f(\hat x)$, a
contradiction.

```{prf:lemma} Diameter bounds
:label: lem-splitting-conditional-gradient-diameter
:enumerator: 3.1

If the intersection is nonempty and $C_i$ has diameter at most $R_i$, then for all $x, y$ in the
product

$$
\operatorname{dist}_D^2(x) \le \sum_{i \in I} \omega_i R_i^2
\quad\text{and}\quad
\|x - y\|^2 \le \sum_{i \in I} \omega_i R_i^2 .
$$
```

For the first bound, apply the parallel-axis identity with a point $z$ of the intersection.

## Convergence of the algorithm

From now on $H$ is a Hilbert space, the sets $C_i$ are compact and convex with diameters at most
$R_i$ and a nonempty intersection, and $f$ is $L$-smooth on the Minkowski combination, which is
where the algorithm evaluates it. Write $R = \sum_{i \in I} \omega_i R_i^2$.

```{prf:definition} Standing assumptions
:label: def-splitting-conditional-gradient-setting
:nonumber:

Weights $\omega$; compact convex sets $C_i$ of diameter at most $R_i$ with a nonempty intersection;
$L \ge 0$; and $f$ with gradient $\nabla f$ on $\sum_{i \in I} \omega_i C_i$ satisfying
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2}\|y - x\|^2$ there.
```

```{prf:definition} Gradient of the penalized function
:label: def-splitting-conditional-gradient-gradient
:nonumber:

The blocks of the gradient of $F_\lambda$ in the weighted product are
$\nabla F_\lambda(x)^i = \nabla f(Ax) + \lambda (x^i - Ax)$.
```

```{prf:definition} Split conditional gradient algorithm
:label: def-splitting-conditional-gradient-algorithm
:nonumber:

A run of Algorithm 2.1 with penalty parameters $\lambda_t$ and step sizes $\gamma_t$ starts in the
product and, in every iteration, lets $v_t^i$ minimize
$\langle \nabla F_{\lambda_t}(x_t)^i, \cdot \rangle$ over $C_i$ (one oracle call per set) and sets
$x_{t+1}^i = x_t^i + \gamma_t (v_t^i - x_t^i)$.
```

```{prf:definition} Frank–Wolfe gap of the penalized problem
:label: def-splitting-conditional-gradient-gap
:nonumber:

The gap at $x$ evaluated at $v$ is
$\sum_{i \in I} \omega_i \langle \nabla F_\lambda(x)^i, x^i - v^i \rangle$; at an oracle answer it
is the Frank–Wolfe gap of $F_\lambda$ over the product.
```

```{prf:lemma} The penalized function is smooth
:label: lem-splitting-conditional-gradient-smooth
:nonumber:

For $\lambda \ge 0$ and $x, y$ in the product, in the weighted norm,

$$
F_\lambda(y) \le F_\lambda(x) + \langle \nabla F_\lambda(x), y - x \rangle
  + \frac{L+\lambda}{2} \|y - x\|^2 ;
$$

if $f$ is convex on $\sum_{i \in I} \omega_i C_i$, then
$F_\lambda(x) + \langle \nabla F_\lambda(x), y - x \rangle \le F_\lambda(y)$.
```

The penalty is an exact quadratic,

$$
\operatorname{dist}_D^2(y) = \operatorname{dist}_D^2(x)
  + 2\sum_{i \in I} \omega_i \langle x^i - Ax, y^i - x^i \rangle + \operatorname{dist}_D^2(y - x) ,
$$

with $0 \le \operatorname{dist}_D^2(y - x) \le \|y - x\|^2$, and $\|A(y - x)\|^2 \le \|y - x\|^2$.

```{prf:lemma} The recursion
:label: lem-splitting-conditional-gradient-recursion
:enumerator: 3.2

Let $f$ be convex, $0 \le \lambda_0 \le \lambda_1 \le \cdots$, $\gamma_t \in [0, 1]$, and let
$x_t^\star$ minimize $F_{\lambda_t}$ over the product. Then
$H_t = F_{\lambda_t}(x_t) - F_{\lambda_t}(x_t^\star)$ satisfies

$$
H_{t+1} \le (1 - \gamma_t) H_t + \frac{\lambda_{t+1} - \lambda_t}{2} R
  + \gamma_t^2 \frac{\lambda_t + L}{2} R .
$$
```

One Frank–Wolfe step on $F_{\lambda_t}$ gives, by smoothness, the oracle and convexity,

$$
F_{\lambda_t}(x_{t+1}) - F_{\lambda_t}(x_t^\star) \le (1 - \gamma_t) H_t
  + \gamma_t^2 (\lambda_t + L) R/2 .
$$

Raising the parameter costs at most $(\lambda_{t+1} - \lambda_t) R/2$, since
$\operatorname{dist}_D^2(x_{t+1}) \le R$ by Lemma 3.1, and the optimal values only increase.

```{prf:theorem} Convex objectives
:label: thm-splitting-conditional-gradient-convex
:enumerator: 3.3

Let $f$ be convex, $\gamma_t = 2/(\sqrt t + 2)$, $\lambda_0 \gt 0$ and
$\lambda_{t+1} = \lambda_t + \lambda_0 (\sqrt t + 2)^{-2}$. Then for every $t \ge 1$

$$
0 \le H_t \le 2R \left( \frac{\lambda_0 (2 \ln(\sqrt t + 2) + \frac14) + L}{\sqrt t + 2}
  + \frac{4 \lambda_0}{(\sqrt t + 2)^2} \right) .
$$

Moreover $F_{\lambda_t}(x_t)$ converges to the optimal value of the splitting problem,
$\operatorname{dist}_D^2(x_t) \to 0$, and for every limit $\bar x$ of a subsequence of the iterates,
$A\bar x$ solves the splitting problem.
```

With $\xi(s) = 2 \ln(\sqrt s + 2) + 4/(\sqrt s + 2)$, whose derivative is $(\sqrt s + 2)^{-2}$, the
mean value theorem gives $(\sqrt{n+1} + 2)^{-2} \le \xi(n+1) - \xi(n)$ and hence
$\lambda_t \le \lambda_0 \xi(t)$. The bound $2R(\lambda_0 \xi(t) + L + \lambda_0/4)/(\sqrt t + 2)$
then propagates through Lemma 3.2 from $t = 1$ on, using
$(\sqrt t + 1)(\sqrt{t+1} + 2) \le (\sqrt t + 2)^2$. The parameters tend to infinity because the
increments dominate $\lambda_0/(9(k+1))$. So by Proposition 2.15 the optimal values converge, and
the penalty forces
$\operatorname{dist}_D^2(x_t) \le 2(F_{\lambda_t}(x_t) - \min f)/\lambda_t \to 0$.

:::{admonition} Errata
:class: warning

Theorem 3.3 claims its bound for every $t \in \mathbb{N}$, and the proof starts the induction at
$t = 0$ with the optimality of $x_0^\star$. But optimality gives
$\langle \nabla F_{\lambda_0}(x_0^\star), x_0 - x_0^\star \rangle \ge 0$, which does not bound $H_0$
from above, and the bound fails at $t = 0$ (see the example below). Since $\gamma_0 = 1$ erases
$H_0$, the bound holds from $t = 1$ on, which is what is formalized. The schedule is stated for
$t \ge 0$; the paper writes $t \ge 1$ and leaves $\lambda_1$ open.
:::

```{prf:example} The bound fails at t = 0
:label: ex-splitting-conditional-gradient-rate-zero
:nonumber:

With one set $C = [0, 1] \subset \mathbb{R}$, $f(s) = 10 s$, $L = \lambda_0 = 1$ and the starting
point $x_0 = 1$, the gap $H_0 = 10$ exceeds the bound $2 \ln 2 + 13/4 \approx 4.64$ that Theorem 3.3
claims for $t = 0$.
```

```{prf:lemma} Gaps of the penalized problems
:label: lem-splitting-conditional-gradient-gaps
:enumerator: 3.5

Let $x$ lie in the product, $\lambda \ge 0$, and let $w$ be an oracle answer for
$\nabla F_\lambda(x)$. For every $v \in \bigcap_{i \in I} C_i$, the gap at the diagonal point
$(v, \ldots, v)$ equals $\langle \nabla f(Ax), Ax - v \rangle + \lambda \operatorname{dist}_D^2(x)$;
it is at most the Frank–Wolfe gap at $w$ and at least
$-\|\nabla f(Ax)\| \sum_{i \in I} \omega_i R_i$.
```

So the gaps that the algorithm can compute bound both the Frank–Wolfe gap of the splitting problem
at the average and the penalty $\lambda \operatorname{dist}_D^2(x)$.

### Nonconvex objectives

Without convexity the gaps $H_t$ need not tend to zero, and the measure of progress is the
Frank–Wolfe gap $G_t$ of the penalized problem, which the algorithm computes at the cost of one
inner product. Let $\|\nabla f\| \le \beta$ on the Minkowski combination.

```{prf:theorem} Nonconvex objectives: the rate
:label: thm-splitting-conditional-gradient-nonconvex
:enumerator: 3.6

Let $\gamma_t = 1/\sqrt{t+1}$, $\lambda_0 \gt 0$ and $\lambda_t = \lambda_0 \sum_{k \lt t} 1/(k+1)$
for $t \ge 1$. Then the gaps $G_t$ are nonnegative and, for every $t \ge 1$,

$$
\frac{1}{t} \sum_{k \lt t} G_k \le
\frac{\beta \sum_{i \in I} \omega_i R_i + (L + 2\lambda_0) R}{\sqrt t}
  + \frac{\ln t}{\sqrt t}\, 2 \lambda_0 R .
$$
```

```{prf:theorem} Nonconvex objectives: stationarity
:label: thm-splitting-conditional-gradient-stationary
:enumerator: 3.6

If moreover $\nabla f$ is continuous on the Minkowski combination, then some subsequence of the gaps
tends to zero, and along every subsequence on which the gaps tend to zero, every limit $\bar x$ of
the iterates has a feasible average $A\bar x \in \bigcap_{i \in I} C_i$ that is stationary for the
splitting problem: $\langle \nabla f(A\bar x), A\bar x - w \rangle \le 0$ for all
$w \in \bigcap_{i \in I} C_i$.
```

A step on $F_{\lambda_k}$ gives
$\gamma_k G_k \le H_k - H_{k+1} + (\lambda_{k+1} - \lambda_k) R/2 + \gamma_k^2 (L + \lambda_k) R/2$,
where now $H_k \le c_k = \beta \sum_{i \in I} \omega_i R_i + \lambda_k R$ by the mean value theorem
and Lemma 3.1. Instead of summing by parts, the potential

$$
\sum_{k \lt t} G_k + \frac{H_t}{\gamma_{t-1}} \le \frac{c_t}{\gamma_{t-1}}
  + \sum_{k \lt t} \gamma_k \frac{L + \lambda_k}{2} R
$$

propagates by induction, and $\sum_{k \lt t} \gamma_k \le 2\sqrt t$ and
$\lambda_t \le \lambda_0(1 + \ln t)$ give the rate. As the averages tend to zero and the gaps are
nonnegative, the gaps are small infinitely often. By Lemma 3.5,
$\lambda_t \operatorname{dist}_D^2(x_t) \le G_t + \beta \sum_{i \in I} \omega_i R_i$, so the limits
lie on the diagonal, and $\langle \nabla f(Ax_t), Ax_t - w \rangle \le G_t$ passes to the limit.

:::{admonition} Stronger than the paper
:class: tip

- **Setting.** The statements hold in every real inner product space; the paper works in a
  real Hilbert space, and completeness is not needed.
- **Proposition 2.15.** The penalty parameters need not be monotone; $\lambda_t \to \infty$
  suffices ([](#prop-splitting-conditional-gradient-values)).
:::

:::{note}
**Differences from the paper.**

- Points of the product are functions $I \to H$ with the weighted sums written out; the distance to
  the diagonal is defined as an infimum and computed by the parallel-axis identity, which also gives
  the projection onto $D$. The setting is a real inner product space; completeness is not needed.
- Lemma 1.3 is stated for $\lambda \ge 0$ (the paper takes $\lambda \gt 0$), which is what the last
  inequality of Corollary 2.12 uses. Corollary 2.12 assumes strictly increasing positive parameters:
  for equal consecutive parameters, two minimizers of the same function can have different values of
  $f \circ A$.
- In Corollary 2.7 the projections onto the sets are given by their variational inequality, and the
  projection onto the product is the componentwise one.
- Example 2.13 assumes $z \gt 0$: for $z = 0$ the average $\lambda z/(1+\lambda)$ equals $z$. The
  paper lists the components of the minimizer in the opposite order.
- Proposition 2.14 (iii), graphical convergence of subdifferentials by Attouch's theorem, is not
  formalized. The lower half of (ii) is stated in every inner product space.
- Proposition 2.15 assumes $f$ continuous, as the standing assumptions do; the paper's proof uses
  this. It does not need the penalty parameters to be monotone, only $\lambda_t \to \infty$.
- In Section 3, smoothness is the quadratic upper bound on the Minkowski combination, where $f$ is
  given a gradient, as the paper's remark after (1.7) allows. Lemma 3.2 only needs nondecreasing
  parameters. The convergence statements of Theorem 3.3 use Proposition 2.15 for $f$ continuous on
  the Minkowski combination.
- Lemma 3.5 is stated at an oracle answer, which attains the supremum by Fact 2.2, and for every
  point of the intersection instead of with suprema.
- Theorem 3.6 assumes a bound $\beta$ on $\|\nabla f\|$ over the Minkowski combination, the paper's
  $\beta_f$. The paper's constant $B = \max(\beta_p \sqrt R, R)$ equals $R$ by Lemma 3.1, and the
  bound is stated with $\ln t$ instead of $\ln(t+1)$. The stationarity part assumes $\nabla f$
  continuous on the Minkowski combination, which the last step of the paper's proof uses, and is
  stated for limits along subsequences on which the gaps vanish.
:::

## Coverage

This entry covers Propositions 2.1, 2.6, 2.11, 2.14 (i) and the lower half of (ii), and 2.15, Fact
2.2, equation (1.6), Corollaries 2.7 and 2.12, Remark 2.8, Lemmas 1.3, 2.10, 3.1, 3.2 and 3.5,
Example 2.13, Theorem 3.3 (corrected) and Theorem 3.6. Not covered are Proposition 2.14 (iii), the
graphical convergence of subdifferentials, Remark 3.4 and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/SplitCG/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/splitting-conditional-gradient.md
```
