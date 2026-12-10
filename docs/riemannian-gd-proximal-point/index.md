---
title: "Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-gd-proximal-point.md
```

:::{note}
This entry formalizes results of the paper *Convergence and Trade-Offs in Riemannian Gradient
Descent and Riemannian Proximal Point* by David Martínez-Rubio, Christophe Roux and Sebastian
Pokutta [@martinezrubio2024convergence]. This first part covers Riemannian gradient descent:
Theorem 1 (with the step size $1/L$ the iterates stay in a ball of radius $\varphi R \zeta_R$
around the minimizer), Proposition 2 (the rates that follow), Theorem 3 (the step size
$1/(\zeta L)$ and the radius $\sqrt{3/2}\, R$) and Theorem 4 (the subgradient method). The
$O$-notation of the paper is replaced by explicit bounds. The entry builds on
[Riemannian optimization: the core](../riemannian-optimization-core/index.md). The manifolds of
the paper are replaced by geodesic spaces that satisfy the upper cosine inequality; that the
manifolds of the paper satisfy it is a theorem of Riemannian geometry, which the core states
and does not prove. Numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Theorem 1, the statement for hyperbolic space.** The theorem states that on a hyperbolic space
the iterates stay in the ball of radius $\varphi R$ around $x^\ast$. The proof repeats the
argument of the general case for curvature $-1$, with a constant $\zeta \ge \zeta_{\varphi R}$
(the paper takes $\varphi \zeta_R$), and needs

$$
(\zeta - 1)\, \Delta_0 + \frac{L R^2}{2} \le \frac{\varphi^2 L R^2}{2} ,
\qquad \Delta_0 = f(x_0) - f(x^\ast) .
$$

For this it quotes Proposition 13 of @criscitiello2023curvature as
$\Delta_0 \le \varphi L R^2/(2 \zeta_R)$ and uses $(\zeta - 1)/\zeta_R \le \varphi$. Three points
fail. First, that proposition has the constant $8$ in place of $\varphi$, which is also how
Remark 13 of the paper quotes it. Second, with the constant $\varphi$ the two bounds give
$(\varphi^2 + 1) L R^2/2$ on the right; the step needs $\Delta_0 \le L R^2/(2 \zeta_R)$. Third,
the displayed inequality is false in general. On hyperbolic space of curvature $-1$ the
function $f = L \log\cosh d(\cdot, x^\ast)$ is g-convex and $L$-smooth, since its Hessian at
distance $d$ from $x^\ast$ has the eigenvalues $L/\cosh^2 d$ and $L$. For $d(x_0, x^\ast) = R$
it has $\Delta_0 = L \log\cosh R$, and the inequality fails for $R \ge 2.22$, even with the
smallest constant $\zeta = \zeta_{\varphi R}$. This example is a computation and is not
formalized. The proposition of Criscitiello and Boumal also assumes that
$f$ is smooth on the ball of radius $R$ around $x_0$, which the ball of radius $\varphi R$
around $x^\ast$ does not contain. So the radius $\varphi R$ is not established, and neither is
Proposition 2 for hyperbolic space. The statement is not refuted: for the function above
gradient descent moves towards $x^\ast$. Formalized here: if
$\zeta_R \Delta_0 \le C\, L R^2/2$ and $C c + 1 \le c^2$, the iterates stay in the ball of radius
$c R$ ([](#thm-riemannian-gd-proximal-point-initial-gap)). The constant $C = 1$ would give
$c = \varphi$. The constant $C = 8$ gives $c = 4 + \sqrt{17} \approx 8.12$ and the rate
$O(L R^2/\varepsilon)$ of Proposition 2, for functions that are smooth on this larger ball
([](#cor-riemannian-gd-proximal-point-hyperbolic)).

**Theorem 4.** The statement omits the hypothesis that $f$ is g-convex in the ball, which the
sentence before the theorem has and the proof uses. In the proof the induction hypothesis is
written as $d(x_t, x^\ast) \le R$ and the constant as $\zeta_R$. The induction gives
$d(x_t, x^\ast) \le \sqrt2 R$, so the constant has to be $\zeta_{\sqrt2 R}$, as in the step size
of the statement.

**Proof of Theorem 3.** The proof says that $C - 1 + \zeta$ is increasing in $\zeta$ with the
limit $3/2$, for $C = \zeta^2/(2\zeta - 1)$. This holds for $(C - 1 + \zeta)/\zeta$, which is
what the estimate uses.

**Remark 12.** The display has the factor $-\eta + L \eta^2$. It should be
$-\eta + L \eta^2/2$, which is negative exactly for $\eta \lt 2/L$, as the remark says.
:::

The rate of a first-order method is stated in terms of constants of the function: its
smoothness $L$, its strong convexity $\mu$, a bound on its gradients. On a Riemannian manifold
with negative curvature these constants depend on the set on which they are measured, and for a
strongly convex function the ratio $L/\mu$ grows with the size of the set. A rate is therefore
complete only together with a set that contains the iterates. Earlier analyses of Riemannian
gradient descent assumed such a set, or assumed a bound on the distances from the iterates to
the minimizer. The paper proves that the iterates of gradient descent stay in a ball around the
minimizer whose radius is determined by the initial distance $R$ and the curvature, so that
convexity and smoothness are needed on this ball only.

Throughout, $M$ is a geodesic space in the sense of the core, with the logarithm $\log_x y$ and
the distance $d$, and it satisfies the upper cosine inequality for a lower curvature bound
$\kappa$:

$$
2 \langle \log_x y, \log_x p \rangle \le \zeta_{d(x, p)}\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 ,
\qquad \zeta_r = r \sqrt{|\kappa|}\, \coth\bigl(r \sqrt{|\kappa|}\bigr)
$$

for $\kappa \lt 0$, and $\zeta_r = 1$ for $\kappa \ge 0$. A function $f$ comes with a field $g$
of tangent vectors, its gradient, and is *g-convex* or *$L$-smooth* on a set if the first-order
inequalities

$$
f(x) + \langle g(x), \log_x y \rangle \le f(y) , \qquad
f(y) \le f(x) + \langle g(x), \log_x y \rangle + \frac{L}{2}\, d(x, y)^2
$$

hold for the points of the set. The point $x^\ast$ is a minimizer, $R$ bounds the distance
$d(x_0, x^\ast)$ of the starting point, and $\varphi = (1 + \sqrt5)/2$ is the golden ratio.

## Gradient descent

```{prf:definition} Riemannian gradient descent
:label: def-riemannian-gd-proximal-point-run
:nonumber:

Let $g$ assign to every point $x$ a vector $g(x) \in T_x M$, and let $\eta$ be a real number. A
sequence $x_0, x_1, \dots$ of points is a *run of gradient descent* with step size $\eta$ for
$g$ if $\log_{x_t} x_{t+1} = -\eta\, g(x_t)$ for all $t$.
```

```{prf:proposition} Runs exist
:label: prop-riemannian-gd-proximal-point-run-exists
:nonumber:

In a space with an exponential map there is, for every field $g$, every $\eta$ and every point
$x_0$, a run of gradient descent with step size $\eta$ for $g$ that starts at $x_0$.
```

With an exponential map the update is $x_{t+1} = \exp_{x_t}(-\eta\, g(x_t))$, as in the paper.
The results below are about runs and need no exponential map, so they also hold on spaces that
are not complete, such as a ball of a manifold. For a field of subgradients the same definition
is the subgradient method.

## One step

```{prf:lemma} The inequality of one step
:label: lem-riemannian-gd-proximal-point-step
:nonumber:

Let $f$ be g-convex and $L$-smooth on the closed ball $B$ of radius $\rho$ around $x^\ast$,
with the gradient $g$. Let $y, y' \in B$ with $\log_y y' = -\sigma\, g(y)$ for some
$\sigma \ge 0$, and let $\lambda \ge 0$ with $\zeta_\rho \le \lambda (2 - L \sigma)$. Then

$$
\sigma \bigl( \lambda\, (f(y') - f(x^\ast)) - (\lambda - 1)(f(y) - f(x^\ast)) \bigr)
  \le \tfrac12 \bigl( d(y, x^\ast)^2 - d(y', x^\ast)^2 \bigr) .
$$
```

Three inequalities are added. Convexity at $y$ gives
$f(y) - f(x^\ast) \le \langle -g(y), \log_y x^\ast \rangle$. The upper cosine inequality for the
points $y$, $y'$, $x^\ast$, with $\log_y y' = -\sigma g(y)$ and $d(y, x^\ast) \le \rho$, turns
this into

$$
2 \sigma\, (f(y) - f(x^\ast)) \le \zeta_\rho\, \sigma^2 \|g(y)\|^2 + d(y, x^\ast)^2
  - d(y', x^\ast)^2 .
$$

Smoothness gives the descent
$f(y') \le f(y) - \sigma (1 - L \sigma/2) \|g(y)\|^2$. Adding $2 \sigma \lambda$ times the
descent to the display leaves the term
$(\zeta_\rho - \lambda (2 - L \sigma))\, \sigma^2 \|g(y)\|^2 \le 0$. The paper makes this
combination with $\lambda = \zeta$ for the step size $1/L$ and with
$\lambda = \zeta^2/(2\zeta - 1)$ for the step size $1/(\zeta L)$.

## Gradient descent stays in a ball

```{prf:theorem} Gradient descent stays in a ball
:label: thm-riemannian-gd-proximal-point-bounded
:nonumber:

Let $f$ be g-convex and $L$-smooth, $L \ge 0$, on the closed ball $B$ of radius $\rho$ around
$x^\ast$, with the gradient $g$, and let $f(x^\ast) \le f(y)$ for all $y \in B$. Let
$\eta \ge 0$ and $\lambda \ge 1$ with $\zeta_\rho \le \lambda (2 - L \eta)$. Let
$x_0, x_1, \dots$ be a run of gradient descent with step size $\eta$ that starts in $B$ with

$$
2 \eta (\lambda - 1)\, (f(x_0) - f(x^\ast)) + d(x_0, x^\ast)^2 \lt \rho^2 .
$$

Then for all $t$ the point $x_t$ lies in $B$, $f(x_{t+1}) \le f(x_t)$, and

$$
\begin{aligned}
& \eta\, (t + \lambda - 1)\, (f(x_t) - f(x^\ast)) + \tfrac12 d(x_t, x^\ast)^2 \\
& \qquad \le \eta (\lambda - 1)\, (f(x_0) - f(x^\ast)) + \tfrac12 d(x_0, x^\ast)^2 .
\end{aligned}
$$
```

Write $\Delta_t = f(x_t) - f(x^\ast)$ and $d_t = d(x_t, x^\ast)$. As long as the points lie in
$B$, the step inequality with $\sigma = \eta$ says that the potential

$$
\Phi_t = \eta \bigl( (\lambda - 1) \Delta_t + \Delta_1 + \dots + \Delta_t \bigr) + \tfrac12 d_t^2
$$

does not increase. Suppose that $x_0, \dots, x_t$ lie in $B$ and $x_{t+1}$ does not. The distance
to $x^\ast$ is continuous along the geodesic from $x_t$ to $x_{t+1}$, so some point $y$ of this
geodesic has distance exactly $\rho$ from $x^\ast$
([core](../riemannian-optimization-core/index.md)). This point is a gradient step from $x_t$
with a step size $s \eta$, $0 \le s \le 1$, and the step inequality applies to it. Since the gap
at $y$ is nonnegative, it gives
$\tfrac12 \rho^2 \le \tfrac12 d_t^2 + s \eta (\lambda - 1) \Delta_t \le \Phi_t \le \Phi_0$, which
contradicts the condition on the starting point. So the run stays in $B$. The function values
decrease because $L \eta \lt 2$, hence $t \Delta_t \le \Delta_1 + \dots + \Delta_t$, and
$\Phi_t \le \Phi_0$ is the last claim. The argument needs neither compactness nor geodesic
convexity of the ball.

```{prf:theorem} The linear rate
:label: thm-riemannian-gd-proximal-point-linear
:nonumber:

In the same situation, let $f$ also be $\mu$-strongly g-convex on $B$ with the gradient $g$,
$\mu \gt 0$. Then for all $t$

$$
f(x_t) - f(x^\ast) \le \bigl( 1 - \mu \eta\, (2 - L \eta) \bigr)^t\, (f(x_0) - f(x^\ast)) .
$$
```

The points stay in $B$ by the theorem. There the gradient dominates the gap,
$f(x) - f(x^\ast) \le \|g(x)\|^2/(2\mu)$ ([core](../riemannian-optimization-core/index.md)), and
the descent $f(x_{t+1}) \le f(x_t) - \eta (1 - L \eta/2) \|g(x_t)\|^2$ contracts the gap by the
factor $1 - \mu \eta (2 - L \eta)$.

```{prf:proposition} Monotone distances
:label: prop-riemannian-gd-proximal-point-fejer
:nonumber:

In the situation of the theorem, let $\zeta_\rho \le 2 - L \eta$ and $d(x_0, x^\ast) \lt \rho$.
Then for all $t$

$$
d(x_{t+1}, x^\ast) \le d(x_t, x^\ast) \qquad \text{and} \qquad
2 \eta\, t\, (f(x_t) - f(x^\ast)) + d(x_t, x^\ast)^2 \le d(x_0, x^\ast)^2 .
$$
```

This is the case $\lambda = 1$. For $\kappa \ge 0$ the constant $\zeta$ is $1$ and the
condition is $L \eta \le 1$: the distance to a minimizer never increases, as in Euclidean space.
For $\kappa \lt 0$ the condition can hold only on balls with $\zeta_\rho \le 2$. The paper
reports that in its experiments the distances to the minimizer decreased monotonically; the
proposition proves this in the stated range only.

## The step size $1/L$

For the step size $1/L$ the condition of the theorem is $\zeta_\rho \le \lambda$, and the
natural choice $\lambda = \zeta_\rho$ makes the condition on the starting point a condition on
the radius: by smoothness $f(x_0) - f(x^\ast) \le L R^2/2$, so it suffices that
$\zeta_\rho R^2 \lt \rho^2$. The constant $\zeta_\rho$ grows at most linearly with $\rho$, and
the inequality holds at the radius $\varphi R \zeta_R$.

```{prf:lemma} The constant at the radius $\varphi R \zeta_R$
:label: lem-riemannian-gd-proximal-point-zeta-golden
:nonumber:

For $R \ge 0$, $\zeta_{\varphi R \zeta_R} \le 1 + \varphi\, \zeta_R^2 \le \varphi^2 \zeta_R^2$.
```

```{prf:theorem} The iterates of gradient descent
:label: thm-riemannian-gd-proximal-point-iterates
:enumerator: 1

Let $f$ be g-convex and $L$-smooth, $L \gt 0$, on the closed ball of radius
$\varphi R \zeta_R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let $x_0, x_1, \dots$ be a run
of gradient descent with step size $1/L$ and $d(x_0, x^\ast) \le R$. Then
$d(x_t, x^\ast) \le \varphi R \zeta_R$ for all $t$.
```

The lemma uses $r \sqrt{|\kappa|} \le \zeta_r \le 1 + r \sqrt{|\kappa|}$, $\zeta_R \ge 1$ and
$\varphi^2 = \varphi + 1$. For $R \gt 0$ its first inequality is strict, so
$\zeta_\rho R^2 \lt \rho^2$ for $\rho = \varphi R \zeta_R$, and the theorem above applies with
$\eta = 1/L$ and $\lambda = \zeta_\rho$. For $R = 0$ the run stays at $x^\ast$.

```{prf:proposition} The rate for the step size $1/L$
:label: prop-riemannian-gd-proximal-point-rate
:nonumber:

In the situation of Theorem 1, with $\rho = \varphi R \zeta_R$, for all $t$

$$
t\, (f(x_t) - f(x^\ast)) \le \frac{\zeta_\rho\, L R^2}{2} .
$$
```

```{prf:proposition} The number of steps, convex case
:label: prop-riemannian-gd-proximal-point-complexity
:enumerator: 2

In the situation of Theorem 1, let $\varepsilon \gt 0$. Then
$f(x_t) - f(x^\ast) \le \varepsilon$ for all

$$
t \ge \frac{\varphi^2 \zeta_R^2\, L R^2}{2 \varepsilon} .
$$
```

```{prf:proposition} The rate for the step size $1/L$, strongly convex case
:label: prop-riemannian-gd-proximal-point-strongly-convex
:nonumber:

In the situation of Theorem 1, let $f$ also be $\mu$-strongly g-convex on the ball, with
$\mu \gt 0$. Then $f(x_t) - f(x^\ast) \le (1 - \mu/L)^t\, (f(x_0) - f(x^\ast))$ for all $t$.
```

```{prf:proposition} The number of steps, strongly convex case
:label: prop-riemannian-gd-proximal-point-strongly-convex-complexity
:enumerator: 2

In the same situation, let $\varepsilon \gt 0$. Then $f(x_t) - f(x^\ast) \le \varepsilon$ for
all

$$
t \ge \frac{L}{\mu}\, \ln \frac{L R^2}{2 \varepsilon} .
$$
```

The rate is the potential inequality of the general theorem, multiplied by $L$, with
$f(x_0) - f(x^\ast) \le L R^2/2$. With $\zeta_\rho \le \varphi^2 \zeta_R^2$ it gives the number
of steps $O(\zeta_R^2 L R^2/\varepsilon)$ of the paper. The strongly convex case is the linear
rate with $\eta = 1/L$, and $(1 - q)^t \le e^{-q t}$ gives the number of steps. The paper
obtains Proposition 2 from the iterate bound and rates proved in other papers
[@zhang2016first; @martinezrubio2023accelerated].

### A bound on the initial gap

The radius $\varphi R \zeta_R$ comes from the bound $f(x_0) - f(x^\ast) \le L R^2/2$. A better
bound on the initial gap gives a smaller ball.

```{prf:theorem} Gradient descent with a bound on the initial gap
:label: thm-riemannian-gd-proximal-point-initial-gap
:nonumber:

Let $c \gt 1$ and $C$ be numbers with $C c + 1 \le c^2$. Let $f$ be g-convex and $L$-smooth,
$L \gt 0$, on the closed ball of radius $c R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let
$x_0, x_1, \dots$ be a run of gradient descent with step size $1/L$, with
$d(x_0, x^\ast) \le R$ and

$$
\zeta_R\, (f(x_0) - f(x^\ast)) \le C\, \frac{L R^2}{2} .
$$

Then for all $t$

$$
d(x_t, x^\ast) \le c R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{c^2 L R^2}{2} .
$$
```

```{prf:proposition} The strongly convex case with a bound on the initial gap
:label: prop-riemannian-gd-proximal-point-initial-gap-strongly-convex
:nonumber:

In the same situation, let $f$ also be $\mu$-strongly g-convex on the ball of radius $c R$,
with $\mu \gt 0$. Then $f(x_t) - f(x^\ast) \le (1 - \mu/L)^t\, (f(x_0) - f(x^\ast))$ for all $t$.
```

```{prf:corollary} The radius with the bound of Criscitiello and Boumal
:label: cor-riemannian-gd-proximal-point-hyperbolic
:nonumber:

Let $f$ be g-convex and $L$-smooth, $L \gt 0$, on the closed ball of radius
$(4 + \sqrt{17}) R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let $x_0, x_1, \dots$ be a
run of gradient descent with step size $1/L$, with $d(x_0, x^\ast) \le R$ and
$\zeta_R\, (f(x_0) - f(x^\ast)) \le 4 L R^2$. Then for all $t$

$$
d(x_t, x^\ast) \le (4 + \sqrt{17})\, R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{(4 + \sqrt{17})^2 L R^2}{2} .
$$
```

The constant satisfies $\zeta_{c R} \le c\, \zeta_R$ for $c \ge 1$
([core](../riemannian-optimization-core/index.md)). So
$(\zeta_{c R} - 1)(f(x_0) - f(x^\ast)) \lt c\, \zeta_R (f(x_0) - f(x^\ast)) \le C c\, L R^2/2$
when the gap is positive, the condition on the starting point of the general theorem holds with
$\rho = c R$ and $\lambda = \zeta_{c R}$ because $C c + 1 \le c^2$, and the same numbers bound
the potential.

The hypothesis on the gap says that it is smaller than the bound of smoothness by the factor
$C/\zeta_R$. In Euclidean space $\zeta = 1$ and nothing is gained. In hyperbolic space of
curvature $-1$ such a bound holds with $C = 8$, by Proposition 13 of
@criscitiello2023curvature, for functions that are g-convex on the whole space and $L$-smooth
on the ball of radius $R$ around $x_0$. The corollary takes this bound as its hypothesis;
$4 + \sqrt{17}$ is the positive solution of $c^2 = 8 c + 1$, and the ball of the corollary
contains the ball around $x_0$. The paper states the radius $\varphi R$ for hyperbolic space,
which is the case $C = 1$, $c = \varphi$ of the theorem; see the errata. For the function
$L \log\cosh d(\cdot, x^\ast)$ on hyperbolic space of curvature $-1$ the quotient
$\zeta_R \Delta_0/(L R^2/2) = 2 \log\cosh R/(R \tanh R)$ is larger than $1$ for every $R \gt 0$
and tends to $2$, so no constant $C \lt 2$ works for all $R$, and this argument cannot give a
radius below $(1 + \sqrt2) R$ for all $R$. The hypothesis on the gap is not derived here: the
entry has no model of hyperbolic space yet.

## The step size $1/(\zeta L)$

A smaller step size keeps the iterates in a smaller ball, at the price of a rate that is
worse by the factor $\zeta$; whether this is a loss depends on the function, since the two
smoothness constants are measured on different balls.

```{prf:theorem} Gradient descent with the step size $1/(\zeta L)$
:label: thm-riemannian-gd-proximal-point-zeta
:enumerator: 3

Let $\zeta = \zeta_{\sqrt{3/2}\, R}$. Let $f$ be g-convex and $L$-smooth, $L \gt 0$, on the
closed ball of radius $\sqrt{3/2}\, R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let
$x_0, x_1, \dots$ be a run of gradient descent with step size $1/(\zeta L)$ and
$d(x_0, x^\ast) \le R$. Then for all $t$

$$
d(x_t, x^\ast) \le \sqrt{3/2}\, R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{3\, \zeta L R^2}{4} .
$$
```

```{prf:theorem} The step size $1/(\zeta L)$, strongly convex case
:label: thm-riemannian-gd-proximal-point-zeta-strongly-convex
:enumerator: 3

In the same situation, let $f$ also be $\mu$-strongly g-convex on the ball, with $\mu \gt 0$.
Then for all $t$

$$
f(x_t) - f(x^\ast) \le \Bigl( 1 - \frac{\mu}{\zeta L} \Bigr)^t (f(x_0) - f(x^\ast)) .
$$
```

```{prf:theorem} The numbers of steps for the step size $1/(\zeta L)$
:label: thm-riemannian-gd-proximal-point-zeta-steps
:enumerator: 3

In the situation of Theorem 3, let $\varepsilon \gt 0$. Then
$f(x_t) - f(x^\ast) \le \varepsilon$ for all $t \ge 3 \zeta L R^2/(4 \varepsilon)$. If $f$ is
also $\mu$-strongly g-convex on the ball, with $\mu \gt 0$, the same holds for all

$$
t \ge \frac{\zeta L}{\mu}\, \ln \frac{L R^2}{2 \varepsilon} .
$$
```

The general theorem applies with $\eta = 1/(\zeta L)$ and
$\lambda = \zeta^2/(2 \zeta - 1)$, for which $\lambda (2 - 1/\zeta) = \zeta$ and
$\lambda \ge 1$. With $f(x_0) - f(x^\ast) \le L R^2/2$ the condition on the starting point is
$((\lambda - 1)/\zeta + 1) R^2 \lt \tfrac32 R^2$, and it holds because
$(\lambda - 1)/\zeta = (\zeta - 1)^2/(\zeta (2 \zeta - 1)) \lt \tfrac12$. The potential
inequality, multiplied by $\zeta L$, gives
$t\, (f(x_t) - f(x^\ast)) \le (\lambda - 1 + \zeta)\, L R^2/2 \le \tfrac32 \zeta\, L R^2/2$. In the
strongly convex case the factor of the linear rate is
$1 - \tfrac{\mu}{\zeta L} (2 - \tfrac1\zeta) \le 1 - \tfrac{\mu}{\zeta L}$.

## The subgradient method

For a function that is not smooth, $g$ is a field of subgradients, and the method needs the
number $N$ of steps in advance.

```{prf:theorem} The subgradient method
:label: thm-riemannian-gd-proximal-point-subgradient
:nonumber:

Let $B$ be the closed ball of radius $\sqrt2 R$ around $x^\ast$ and $\zeta = \zeta_{\sqrt2 R}$.
Let $B$ be geodesically convex, let $f$ be g-convex on $B$ with the field $g$, let
$\|g(y)\| \le G$ and $f(x^\ast) \le f(y)$ for all $y \in B$. Let $\eta \ge 0$ and $N \ge 1$ with
$\zeta N (\eta G)^2 \le R^2$. Let $x_0, x_1, \dots$ be points with
$\log_{x_t} x_{t+1} = -\eta\, g(x_t)$ for all $t \lt N$ and $d(x_0, x^\ast) \le R$. Then
$d(x_t, x^\ast) \le \sqrt2 R$ for all $t \le N$, and the uniform geodesic average $\bar x$ of
$x_0, \dots, x_{N-1}$ satisfies

$$
2 \eta N\, (f(\bar x) - f(x^\ast)) \le R^2 + \zeta N (\eta G)^2 .
$$
```

```{prf:theorem} The rate of the subgradient method
:label: thm-riemannian-gd-proximal-point-subgradient-rate
:enumerator: 4

In the same situation with $G, R \gt 0$ and the step size $\eta = R/(G \sqrt{\zeta N})$, the
points $x_0, \dots, x_N$ lie in $B$, and

$$
f(\bar x) - f(x^\ast) \le \frac{\sqrt{\zeta}\, G R}{\sqrt N} .
$$
```

```{prf:theorem} The number of steps of the subgradient method
:label: thm-riemannian-gd-proximal-point-subgradient-steps
:enumerator: 4

In the situation of Theorem 4, let $\varepsilon \gt 0$. If
$N \ge \zeta\, G^2 R^2/\varepsilon^2$, then $f(\bar x) - f(x^\ast) \le \varepsilon$.
```

As in the step inequality, convexity and the upper cosine inequality give, for a point $x_i$
in $B$,

$$
2 \eta\, (f(x_i) - f(x^\ast)) \le \zeta\, (\eta G)^2 + d(x_i, x^\ast)^2 - d(x_{i+1}, x^\ast)^2 .
$$

The sum over $i \lt t$ is
$2 \eta \sum_{i \lt t} (f(x_i) - f(x^\ast)) + d(x_t, x^\ast)^2 \le R^2 + \zeta\, t\, (\eta G)^2$,
which is at most $2 R^2$ for $t \le N$. Since the gaps are nonnegative, $x_t$ lies in $B$, and
the induction continues. For $t = N$ the inequality bounds the average of the gaps, and
Jensen's inequality for geodesic averages
([core](../riemannian-optimization-core/index.md)) bounds the gap of the average. The
geodesic average is $\bar x_0 = x_0$ and
$\bar x_{t+1} = \gamma_{\bar x_t x_{t+1}}(1/(t + 2))$, the point of the geodesic from
$\bar x_t$ to $x_{t+1}$ at the parameter $1/(t+2)$.

:::{admonition} Stronger than the paper
:class: tip

- **Theorems 1 and 3.** Both are cases of one statement for every step size $\eta$ with
  $L \eta \lt 2$ ([](#thm-riemannian-gd-proximal-point-bounded)), which also bounds
  $d(x_t, x^\ast)^2/2$ together with the gap. The paper proves the two theorems separately.
- **Proposition 2 and Theorem 3.** The rates have explicit constants:
  $f(x_t) - f(x^\ast) \le \zeta_\rho L R^2/(2t) \le \varphi^2 \zeta_R^2 L R^2/(2t)$
  ([](#prop-riemannian-gd-proximal-point-rate)) and
  $f(x_t) - f(x^\ast) \le 3 \zeta L R^2/(4t)$ ([](#thm-riemannian-gd-proximal-point-zeta)), and
  $(L/\mu) \ln(L R^2/(2 \varepsilon))$ steps under strong convexity
  ([](#prop-riemannian-gd-proximal-point-strongly-convex-complexity)). The paper states the
  rates in $O$-notation; the constant $3/4$ is the one of its proof of Theorem 3.
- **Theorem 3, strongly convex case.** The gap contracts by the factor $1 - \mu/(\zeta L)$ in
  every step, which gives $(\zeta L/\mu) \ln(L R^2/(2 \varepsilon))$ steps
  ([](#thm-riemannian-gd-proximal-point-zeta-steps)). The argument of the paper, by restarts,
  gives $\lceil 3 \zeta L/\mu \rceil \lceil \log_2(L R^2/\varepsilon) \rceil$ steps.
:::

:::{note}
**Differences from the paper.**

- *The setting.* The paper works on uniquely geodesic Riemannian manifolds with sectional
  curvature bounded below by $\kappa_{\min}$. Here $M$ is a geodesic space of the core with the
  upper cosine inequality for $\kappa$ as a hypothesis. That the manifolds of the paper satisfy
  it is the lemma of Zhang and Sra that the paper also uses (its Remark 22); it is not
  formalized.
- *Functions.* The paper assumes that $f$ is differentiable on an open set that contains the
  ball. Here $f$ comes with a field $g$ that satisfies the first-order inequalities on the
  ball, and no derivative is defined.
- *The minimizer.* In the paper $x^\ast$ is a minimizer of $f$, so its gradient vanishes. Here
  the hypothesis of the results for smooth functions is $g(x^\ast) = 0$, which with convexity
  makes $x^\ast$ a minimizer over the ball; the general theorem and the subgradient method
  assume that $x^\ast$ minimizes $f$ over the ball.
- *Iterates.* The paper defines the iterates with the exponential map. Here the statements are
  about sequences that satisfy $\log_{x_t} x_{t+1} = -\eta\, g(x_t)$, which exist when there is
  an exponential map ([](#prop-riemannian-gd-proximal-point-run-exists)).
- *Proofs of Theorems 1 and 3.* The paper takes the largest step size $\eta_\ast$ for which the
  step ends in the ball, which uses that the ball is compact, and shows that it is at least the
  step size of the method. This gives the claim when the step sizes that end in the ball form
  an interval, as for a geodesically convex ball. Here the argument is run from the other end:
  if the step left the ball, the intermediate value theorem gives a shorter step that ends on
  the boundary of the ball, and the estimate of the paper excludes this. Neither compactness
  nor convexity of the ball is used.
- *Proposition 2.* The paper refers to rates proved elsewhere. Here the rates follow from the
  potential of the general theorem and from the contraction of the gap.
- *Theorem 4.* The paper assumes that $f$ is $L_p$-Lipschitz on the ball and uses that the
  subgradients have norm at most $L_p$. Here the bound $G$ on the norms of the subgradients is
  the hypothesis. That the ball is geodesically convex is a hypothesis; for an upper curvature
  bound $\kappa_{\max} \le 0$ it follows from the lower cosine inequality
  ([core](../riemannian-optimization-core/index.md)). The update rule is required for the
  first $N$ steps only.
- *Hyperbolic space.* The statements of Theorem 1 and Proposition 2 for hyperbolic space are
  replaced by statements with a hypothesis on the initial gap; see the errata.
- *Additions.* The proposition on monotone distances
  ([](#prop-riemannian-gd-proximal-point-fejer)) is not in the paper.
:::

## Coverage

This part covers the results of the paper on gradient descent: Theorem 1, Proposition 2,
Theorem 3 and Theorem 4, and Remark 12 through the descent of a gradient step. Of the
auxiliary results of the paper, Proposition 20, Lemmas 17, 24, 25, 27 and 29 and
Corollaries 26 and 28 are in the [core](../riemannian-optimization-core/index.md), in the
forms stated there and Lemma 29 for minimization only; Lemma 21, Remark 22 and Lemma 23 are
the comparison inequalities that the core takes as hypotheses. Not covered
yet: the composite method (Proposition 5), the proximal point method and its inexact version
(Proposition 6, Theorem 7), their implementations (Propositions 8 and 9, Lemma 14), the Moreau
envelope (Lemma 10, Theorem 11, Proposition 19), and the reduction of Remark 13.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianGD/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-gd-proximal-point.md
```
