---
title: "Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-min-max-acceleration.md
```

:::{note}
This entry formalizes results of the paper *Accelerated Methods for Riemannian Min-Max
Optimization Ensuring Bounded Geometric Penalties* by David Martínez-Rubio, Christophe Roux,
Christopher Criscitiello and Sebastian Pokutta [@martinezrubio2025accelerated]. It covers
projected Riemannian gradient descent (Proposition 6 and Lemma 25), comparisons of gaps and
distances (Lemma 11), value functions and attainment (Lemma 36), and best-response sensitivity
(Lemma 40). Numbers refer to arXiv v2.
:::

:::{admonition} Errata
:class: warning

- **Proposition 6.** The proof's factor $1-\mu/(4L\zeta_R)$ yields $4L\zeta_R/\mu$, not
  $2L\zeta_R/\mu$, in front of the logarithm by the stated exponential estimate. The formal
  proof keeps the strong convexity along the comparison geodesic and obtains the sharper factor
  $1-\min\{1,\mu/(L\zeta_R)\}$ for step size $1/L$
  ([](#prop-riemannian-min-max-acceleration-prgd-round)). Also, a Lipschitz constant of $f$
  restricted to $X$ need not bound the ambient gradient: on a horizontal unit segment,
  $f(u,v)=u^2/2+C v$ is $1$-Lipschitz but its gradient has a normal component of size $|C|$.
  The formal rate uses a trial-radius bound, with one way to supply it in
  [](#lem-riemannian-min-max-acceleration-prgd-radius).
- **Proof of Lemma 11(iii).** In the intermediate bound after the squared triangle inequality,
  the error term is $4\hat\varepsilon/\mu_x$, not $4\hat\varepsilon/\mu_x^2$, and the sensitivity
  coefficient is $2L_{xy}^2/\mu_x^2+1$, not $2L_{xy}^2/\mu_x+1$. The statement of the lemma
  already has the correct constants ([](#lem-riemannian-min-max-acceleration-approx-response)).
- **Lemma 25.** The radius $\|g(x)\|/L$ is the distance from $x$ to the trial point *before*
  projection, not to the projected point. For example, on $[0,1]$ with $f(x)=x+x^2/2$ and step
  size $1$, the trial from $0$ is $-1$ and the projection returns to $0$
  ([](#lem-riemannian-min-max-acceleration-prgd-warm-start)).
- **Lemma 36, attainment.** The proof claims that compact superlevel sets at one $\tilde x$
  suffice to attain the maximum at every $x$. Compactness of the intersection of different
  slices' superlevel sets does not give compactness of an individual slice's superlevel set.
  [](#thm-riemannian-min-max-acceleration-one-slice) refutes the one-slice claim, and
  [](#lem-riemannian-min-max-acceleration-attainment) gives a sufficient condition for each slice.
  The convexity of the finite upper value is unaffected.
- **Lemma 40.** The response $x^*(y)$ minimizes $f(\cdot,y)$, not maximizes it
  ([](#def-riemannian-min-max-acceleration-min-response)).
:::

For $\min_{x\in X}\max_{y\in Y} f(x,y)$, a saddle point gives the same value whether the first
or second variable is optimized first. Away from the saddle, the two values can differ. The
acceleration analysis uses both that difference and distances to the saddle, and sometimes gets
only an approximate best response in one variable. The lemmas below connect these quantities.

The spaces and their tangent fields are those of
[Riemannian optimization: the core](../riemannian-optimization-core/index.md). We write $d$
for the distance in either factor, $\log$ for the logarithm and $\Gamma$ for transport. A saddle
point $(p,q)$ is a minimizing response to $q$ and a maximizing response to $p$. The min-max
lemmas below need no curvature comparisons. The projected-gradient section uses the upper
and lower cosine inequalities and a nonpositive upper curvature bound.

## Best responses

```{prf:definition} Minimizing response
:label: def-riemannian-min-max-acceleration-min-response
:nonumber:

A point $a\in X$ is a minimizing response to $y$ if $f(a,y)\le f(u,y)$ for all $u\in X$.
```

```{prf:definition} Maximizing response
:label: def-riemannian-min-max-acceleration-max-response
:nonumber:

A point $b\in Y$ is a maximizing response to $x$ if $f(x,v)\le f(x,b)$ for all $v\in Y$.
```

```{prf:lemma} Sensitivity of the minimizing response
:label: lem-riemannian-min-max-acceleration-min-lipschitz
:enumerator: 40

Let $X$ be geodesically convex, $a$ a minimizing response to $y$ and $b$ one to $z$. The slice
at $y$ has the first-order strong convexity bound with modulus $\mu\gt0$ and gradient
$g(\cdot,y)$. Both slices have first-order smoothness bounds with their respective gradients. If
$\|g(b,y)-g(b,z)\|\le Ld(y,z)$, then $d(a,b)\le (L/\mu)d(y,z)$.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-min-lipschitz)
:nonumber:

By [gradient monotonicity](../riemannian-optimization-core/index.md#prop-riemannian-optimization-core-gradient-monotone)
for the slice at $y$, $\mu d(a,b)^2$ is at most
$\langle \Gamma_b^a g(b,y)-g(a,y),\log_a b\rangle$. First-order optimality gives
$\langle g(a,y),\log_a b\rangle\ge0$ and
$\langle \Gamma_b^a g(b,z),\log_a b\rangle=-\langle g(b,z),\log_b a\rangle\le0$.
Subtract the second transported gradient and apply Cauchy–Schwarz. This bounds
$\mu d(a,b)^2$ by $Ld(y,z)d(a,b)$; divide when $d(a,b)\ne0$.
```

```{prf:lemma} Sensitivity of the maximizing response
:label: lem-riemannian-min-max-acceleration-max-lipschitz
:enumerator: 40

Let $Y$ be geodesically convex, $a$ a maximizing response to $x$ and $b$ one to $z$. The slice
at $x$ has the first-order strong concavity bound with modulus $\mu\gt0$, and the negatives
of both slices have first-order smoothness bounds with the negated gradient fields. If the second-variable gradients at $b$
differ by at most $Ld(x,z)$, then $d(a,b)\le (L/\mu)d(x,z)$.
```

Apply the minimizing result to $(v,u)\mapsto -f(u,v)$. A uniform cross-gradient bound on both
slices, as in Assumption 1 of the paper, gives the advertised Lipschitz bound for every choice
of responses on the set where they exist.

## Values and attainment

```{prf:definition} Upper value
:label: def-riemannian-min-max-acceleration-upper-value
:nonumber:

$\phi(x)=\sup_{v\in Y} f(x,v)$, used for nonempty slices bounded above. At a maximizing
response $b$, its value is $f(x,b)$.
```

```{prf:definition} Lower value
:label: def-riemannian-min-max-acceleration-lower-value
:nonumber:

$\psi(y)=\inf_{u\in X} f(u,y)$, used for nonempty slices bounded below. At a minimizing
response $a$, its value is $f(a,y)$.
```

```{prf:lemma} Strong convexity of the upper value
:label: lem-riemannian-min-max-acceleration-upper-convex
:enumerator: 36

If $Y\ne\varnothing$, $f(x,\cdot)$ is bounded above for every $x\in X$, and all the
first-variable slices are $\mu$-strongly geodesically convex on $X$, then so is $\phi$.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-upper-convex)
:nonumber:

For every fixed $v\in Y$, apply the slice inequality to $x,z\in X$ and a point at fraction
$t$ of their geodesic. Bound $f(x,v)$ and $f(z,v)$ by $\phi(x)$ and $\phi(z)$. The right
side no longer depends on $v$, so taking the supremum preserves the inequality.
```

```{prf:lemma} Strong concavity of the lower value
:label: lem-riemannian-min-max-acceleration-lower-concave
:enumerator: 40

If $X\ne\varnothing$, $f(\cdot,y)$ is bounded below for every $y\in Y$, and all the
second-variable slices are $\mu$-strongly geodesically concave on $Y$, then so is $\psi$.
```

```{prf:lemma} Attainment from a compact superlevel set
:label: lem-riemannian-min-max-acceleration-attainment
:enumerator: 36

For a fixed $x$, suppose $A=\{v\in Y:f(x,v)\ge c\}$ is nonempty and compact for some $c$,
and $f(x,\cdot)$ is upper semicontinuous on $A$. There is a maximizing response $b$, and
$\phi(x)=f(x,b)$.
```

Take a maximum on $A$ by upper semicontinuity. All values outside $A$ are less than $c$, so this
is a maximum on $Y$ as well.

```{prf:theorem} Compact superlevels at one slice are not enough
:label: thm-riemannian-min-max-acceleration-one-slice
:nonumber:

On $X=[0,1]$ and $Y=[0,\infty)$ take $f(x,y)=x^2+(2x-1)y$. The slices are lower
semicontinuous and $2$-strongly convex in $x$, and upper semicontinuous and concave in $y$.
Every superlevel of the slice at $x=0$ is compact, but the slice at $x=1$ is unbounded above.
```

At $0$ the slice is $-y$, so the superlevel of height $c$ is $[0,-c]$ (empty if $c>0$).
At $1$ the slice is $1+y$. In particular, even on a compact minimizing domain, one
sup-compact slice cannot replace a condition at the slice being maximized.

## Gaps and distances

```{prf:definition} Duality gap
:label: def-riemannian-min-max-acceleration-duality-gap
:nonumber:

For a feasible pair $(x,y)$ with finite values, $G(x,y)=\phi(x)-\psi(y)$.
```

Fix a saddle point $(p,q)$ of value $v_*=f(p,q)$. The one-sided gaps are
$G_x(x)=\phi(x)-v_*$ and $G_y(y)=v_*-\psi(y)$.

```{prf:lemma} The two one-sided gaps
:label: lem-riemannian-min-max-acceleration-gap-decomposition
:enumerator: 11(i)

$G(x,y)=G_x(x)+G_y(y)$, with both summands nonnegative and at most $G(x,y)$.
```

```{prf:proposition} Gap and approximate saddle point
:label: prop-riemannian-min-max-acceleration-approx-saddle
:nonumber:

For a feasible pair with finite values, $G(x,y)\le\varepsilon$ if and only if
$f(x,b)-f(a,y)\le\varepsilon$ for all $(a,b)\in X\times Y$. No saddle point need be given
for this equivalence.
```

The first assertion uses $\psi(y)\le f(p,y)\le v_*\le f(x,q)\le\phi(x)$. For the second,
any difference against a comparator pair is at most $G$. Conversely, take a supremum in $b$
and an infimum in $a$ in the comparator bounds. This gives the
[core's approximate saddle criterion](../riemannian-optimization-core/index.md#def-riemannian-optimization-core-approx-saddle-point).

```{prf:lemma} One-sided gaps control distance
:label: lem-riemannian-min-max-acceleration-gap-to-distance
:enumerator: 11(ii)

On geodesically convex sets, assume $f(\cdot,q)$ is $\mu_x$-strongly convex and
$f(p,\cdot)$ is $\mu_y$-strongly concave with $\mu_x,\mu_y\gt0$. Then
$$
d(x,p)^2\le 2G_x(x)/\mu_x,\qquad d(y,q)^2\le 2G_y(y)/\mu_y.
$$
```

Apply [quadratic growth](../riemannian-optimization-core/index.md#prop-riemannian-optimization-core-quadratic-growth)
on the saddle slices. For example $f(x,q)-v_*\ge (\mu_x/2)d(x,p)^2$, and the upper value at
$x$ is at least $f(x,q)$.

```{prf:lemma} One gap and an approximate response
:label: lem-riemannian-min-max-acceleration-approx-response
:enumerator: 11(iii)

Let $G_y(y)\le\varepsilon$ and let $x$ satisfy $f(x,y)-\psi(y)\le\hat\varepsilon$.
Suppose $-f(p,\cdot)$ and $f(\cdot,y)$ are strongly convex on their geodesically convex
sets with positive moduli $\mu_y,\mu_x$, respectively. For a minimizing response $a$ to $y$
with $d(a,p)\le K_x d(y,q)$,
$$
d(x,p)^2+d(y,q)^2\le
\frac{4\hat\varepsilon}{\mu_x}+(2K_x^2+1)\frac{2\varepsilon}{\mu_y}.
$$
In particular one can take $K_x=L_{xy}/\mu_x$ under the response hypotheses.
```

Quadratic growth at $a$ gives $d(x,a)^2\le 2\hat\varepsilon/\mu_x$. Use
$d(x,p)^2\le 2d(x,a)^2+2d(a,p)^2$ and the one-sided distance bound in $y$.

```{prf:lemma} Distance controls the gap
:label: lem-riemannian-min-max-acceleration-distance-to-gap
:enumerator: 11(iv)

At $(x,y)$, suppose $f(\cdot,y)$ is $P_x$-Lipschitz and $f(x,\cdot)$ is $P_y$-Lipschitz.
Let their responses $a,b$ satisfy $d(a,p)\le K_x d(y,q)$ and $d(b,q)\le K_y d(x,p)$.
Then
$$
G(x,y)\le d(y,q)(P_y+P_xK_x)+d(x,p)(P_x+P_yK_y).
$$
```

Split $G$ at $f(x,y)$. The two differences are at most $P_x d(x,a)$ and $P_y d(y,b)$.
The triangle inequality and the response bounds give the result. For the paper's constants
use $K_x=L_{xy}/\mu_x$ and $K_y=L_{xy}/\mu_y$.

## Projected Riemannian gradient descent

For this section $f$ is a one-variable objective on a geodesically convex set $X$.
It is $L$-smooth and $\mu$-strongly convex in the core's first-order sense, with the same
field $g$ and $\mu\ge0$. Use step size $\eta\gt0$ with $\eta L\le1$. Write $\zeta_R$ for the
constant of the lower curvature bound at radius $R$.

```{prf:definition} A projected-gradient step
:label: def-riemannian-min-max-acceleration-prgd-step
:nonumber:

From $x$, take a trial point $z$ with $\log_x z=-\eta g(x)$. The next point $x^+$ is a
metric projection of $z$ onto $X$. The trial need not be feasible. Its displacement is
$d(x,z)=\eta\|g(x)\|$.
```

```{prf:definition} A projected-gradient run
:label: def-riemannian-min-max-acceleration-prgd-run
:nonumber:

Start at $x_0\in X$. For $k\lt N$, the triple $(x_k,z_k,x_{k+1})$ is a projected-gradient
step. Only the first $N$ steps and their trials are prescribed.
```

```{prf:lemma} The projected step comparison
:label: lem-riemannian-min-max-acceleration-prgd-model
:nonumber:

For $x,p\in X$, a step $(x,z,x^+)$ and $d(x,z)\le R$,
$$
2\eta(f(x^+)-f(p))+d(x^+,p)^2+(1-\eta L)d(x,x^+)^2
\le (\zeta_R-\eta\mu)d(x,p)^2.
$$
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-prgd-model)
:nonumber:

Use the lower cosine inequality to bound the smoothness model at $x^+$ by the difference of
squared distances to $z$. Projection gives $d(x^+,z)^2+d(x^+,p)^2\le d(p,z)^2$. The upper
cosine inequality bounds this last square from $x$, with the coefficient $\zeta_R$. Substitute
$\log_x z=-\eta g(x)$ and use strong convexity to bound the linear term against $f(p)$.
```

```{prf:lemma} Warm start from distance
:label: lem-riemannian-min-max-acceleration-prgd-warm-start
:enumerator: 25

Under the same assumptions, $f(x^+)-f(p)\le (\zeta_R/(2\eta))d(x,p)^2$. This also holds
for $\mu=0$.
```

```{prf:proposition} Contraction in one projected round
:label: prop-riemannian-min-max-acceleration-prgd-round
:enumerator: 6

For any comparator $p\in X$ and a trial displacement at most $R$,
$$
f(x^+)-f(p)\le(1-\alpha)(f(x)-f(p)),\qquad
\alpha=\min\{1,\eta\mu/\zeta_R\}.
$$
```

```{prf:proof} of [](#prop-riemannian-min-max-acceleration-prgd-round)
:nonumber:

In [](#lem-riemannian-min-max-acceleration-prgd-model), compare with the point at fraction
$\alpha$ of the geodesic from $x$ to $p$. Strong convexity along that geodesic subtracts
$(\mu/2)\alpha(1-\alpha)d(x,p)^2$ from the interpolated objective. Combined with the
$-\eta\mu$ in the step comparison, the remaining squared-distance term has coefficient
$\alpha(\zeta_R\alpha-\eta\mu)/(2\eta)\le0$.
```

```{prf:proposition} Rates from an initial gap or distance
:label: prop-riemannian-min-max-acceleration-prgd-rate
:enumerator: 6

If $d(x_k,z_k)\le R$ for $k\lt N$, set $Q=1-\min\{1,\eta\mu/\zeta_R\}$,
$A=f(x_0)-f(p)$ and $B=\zeta_R d(x_0,p)^2/(2\eta)$. Then
$$
f(x_n)-f(p)\le Q^n A\quad(n\le N),\qquad
f(x_{n+1})-f(p)\le Q^n B\quad(n\lt N).
$$
```

The first estimate iterates the one-step contraction. The second starts with the
projected warm start, then applies the same contraction.

```{prf:corollary} A sufficient budget for accuracy
:label: cor-riemannian-min-max-acceleration-prgd-accuracy
:nonumber:

In the rate statement let $A\ge0$ (for instance, $p$ minimizes $f$ on $X$), $\mu\gt0$,
and $\varepsilon\gt0$. It suffices that
$$
N\ge \frac{\zeta_R}{\eta\mu}\ln\frac{A}{\varepsilon}
\quad\text{or}\quad
N\ge1\quad\text{and}\quad N-1\ge\frac{\zeta_R}{\eta\mu}\ln\frac{B}{\varepsilon}.
$$
Then $f(x_N)-f(p)\le\varepsilon$. A zero prefactor needs no decay: zero rounds suffice
if $A=0$, or one round if $B=0$.
```

Use $Q\le \exp(-\eta\mu/\zeta_R)$ in the geometric rates. The budgets count projected steps
of a run, not the cost of computing any projection.

```{prf:lemma} A radius bound from the initial gradient
:label: lem-riemannian-min-max-acceleration-prgd-radius
:nonumber:

Suppose $d(u,x_0)\le D$ on $X$ and the gradient field is $G$-Lipschitz under parallel transport.
Then every trial in the run has $d(x_k,z_k)\le\eta(\|g(x_0)\|+GD)$.
```

The transport is an isometry, so the change in gradient norm is at most $Gd(x_k,x_0)$. This
bound does not identify a Lipschitz constant of the objective on $X$ with the ambient
norm of its gradient.

```{prf:corollary} Existence of finite projected runs
:label: cor-riemannian-min-max-acceleration-prgd-exists
:nonumber:

On a compact set $X$ in a space with an exponential map, there is a projected-gradient run
of any length from any $x_0\in X$. This existence statement does not require the comparison
inequalities.
```

Use the exponential map for each trial, then choose a point minimizing distance on the compact
set. This proves existence, not an implementation of the projection oracle.

:::{admonition} Stronger than the paper
:class: tip

- **Proposition 6 and Lemma 25.** The one-step comparison keeps a squared projection
  residual, and the geometric rate uses the factor $1-\min\{1,\eta\mu/\zeta_R\}$ in place
  of the proof's $1-\mu/(4L\zeta_R)$ when $\eta=1/L$. It allows every $0\lt\eta\le1/L$ and
  does not need compactness given the run. The one-step estimate applies against any feasible
  comparator ([](#lem-riemannian-min-max-acceleration-prgd-model),
  [](#prop-riemannian-min-max-acceleration-prgd-round),
  [](#prop-riemannian-min-max-acceleration-prgd-rate)).
- **Lemma 40.** Each distance bound uses strong convexity or concavity on just the first
  slice, and a cross-gradient estimate only at the second response. The parameter space
  of the responses need only be a metric space
  ([](#lem-riemannian-min-max-acceleration-min-lipschitz),
  [](#lem-riemannian-min-max-acceleration-max-lipschitz)).
- **Lemmas 36 and 40.** For inheritance of the modulus, the optimized variable can be an
  arbitrary index set. Neither attainment, semicontinuity nor any convexity in that variable
  is required ([](#lem-riemannian-min-max-acceleration-upper-convex),
  [](#lem-riemannian-min-max-acceleration-lower-concave)).
- **Lemma 11.** The bounds do not need Hadamard comparisons or closed feasible sets. Growth
  is used only on the indicated slices; the distance-to-gap comparisons take the two response
  sensitivities separately and do not require a smoothness bound if those sensitivities are
  already known ([](#lem-riemannian-min-max-acceleration-gap-to-distance),
  [](#lem-riemannian-min-max-acceleration-approx-response),
  [](#lem-riemannian-min-max-acceleration-distance-to-gap)).
:::

:::{note}
**Differences from the paper.** Best responses are point-and-optimality witnesses, not evaluations
of an implemented solver. The value functions use real suprema and infima with explicit
nonemptiness and boundedness, or with witnesses of attainment. First-order optimality and
strong monotonicity used here (Proposition 38 and Lemma 39 of the paper) are results of the
[core](../riemannian-optimization-core/index.md). Projected gradient descent is a finite run
relation with explicit comparison and trial-radius hypotheses; the rate does not require an
executable exponential map or projection.
:::

## Coverage

Covered: Proposition 6 and Lemma 25 (projected gradient descent and its warm start), Lemma 11,
the value and best-response bounds of Lemma 40, and Lemma 36 with the slice-wise attainment
condition and a counterexample to the one-slice claim. Not yet covered: the minimax existence
theorem, strongly convex acceleration, extragradient, alternating best response and RAMMA.
No solver costs are asserted.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianMinMax/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-min-max-acceleration.md
```
