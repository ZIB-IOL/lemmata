---
title: "Implicit Riemannian optimism with applications to min-max problems [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-implicit-optimism.md
```

:::{note}
This entry formalizes results of the paper *Implicit Riemannian Optimism with Applications to
Min-Max Problems* by Christophe Roux, David Martínez-Rubio and Sebastian Pokutta
[@roux2025implicit]. This first part covers the online method RIOD: Theorem 1 (its regret
against a fixed comparator) and Theorem 7 (its dynamic regret, for strongly convex losses),
both with the precision of Algorithm 1 for the inexact updates, and the inequality of one
round on which the min-max method of the paper is built. For exact updates it proves bounds
with better constants. The entry builds on
[Riemannian optimization: the core](../riemannian-optimization-core/index.md). The Hadamard
manifolds of the paper are replaced by geodesic spaces that satisfy the comparison
inequalities for an upper curvature bound that is nonpositive; for hyperbolic spaces these
inequalities are proved in [Spaces of constant curvature](../constant-curvature-spaces/index.md).
The min-max method RIODA and the implementation of the updates are the subject of later
parts. Numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Theorem 7.** The theorem is stated for every $\eta \gt 0$ and every $\mu \ge 0$. The proof
bounds the term $-\tfrac{\mu}{2} d(x_{t+1}^\ast, u_t)^2$ by
$-\tfrac{\mu}{4} d(x_{t+1}, u_t)^2 + \tfrac{\mu}{2} \bar\epsilon_t\, d(x_t, x_{t+1}^\ast)^2$ and
then counts the last term as $\tfrac{1}{2\eta} \bar\epsilon_t\, d(x_t, x_{t+1}^\ast)^2$, in the
coefficient $\bar\epsilon_t (2 + \Delta_t^{-1})$ of its display (13). This needs
$\mu \eta \le 1$, which is not among the hypotheses. It holds for $\mu = 0$, so Theorem 1 is
not affected, and in the min-max method of the paper, where $\eta = 1/(4L)$. Formalized here:
the theorem with the hypothesis $\mu \eta \le 1$
([](#thm-riemannian-implicit-optimism-dynamic-regret)). Without it the theorem is not
established; it is not refuted.

**Proof of Theorem 7, display (16).** The coefficient of $d(x_{t+1}, u_t)^2$ is printed as
$\Delta_t^{-1} - 1 - \mu\eta/2$. It is $\Delta_t - 1 - \mu\eta/2$, as in display (13) and in
Lemma 8.

**Proof of Theorem 7, the last step.** With
$v = \nabla \ell_t(\tilde x_t) - \nabla \tilde\ell_t(\tilde x_t)$, the term
$\langle v, -\operatorname{Log}_{\tilde x_t}(x_{t+1}) \rangle$ is bounded by

$$
\eta \|v\|^2 + \frac{1}{4\eta}\, d(\tilde x_t, x_{t+1})^2 , \qquad
d(\tilde x_t, x_{t+1})^2 \le 2\, d(\tilde x_t, \tilde x_t^\ast)^2
  + 2\, d(\tilde x_t^\ast, x_{t+1})^2 .
$$

This adds $1$ to the coefficient $C_t - \tfrac34$ of
$\tfrac{1}{2\eta} d(\tilde x_t^\ast, x_{t+1})^2$, which gives $C_t + \tfrac14$ and not the
$C_t - \tfrac14$ of the paper, so the term cannot be dropped. The conclusion holds under the
same condition $C_t + \bar\epsilon_t \le \tfrac14$ with a finer splitting,

$$
d(\tilde x_t, x_{t+1})^2 \le (1 + 2\bar\epsilon_t)\, d(\tilde x_t^\ast, x_{t+1})^2
  + \bigl( \bar\epsilon_t + \tfrac12 \bigr)\, d(x_t, \tilde x_t^\ast)^2 ,
$$

which follows from
$d(\tilde x_t, \tilde x_t^\ast)^2 \le \bar\epsilon_t\, d(x_t, \tilde x_t^\ast)^2$. In the same
display of the paper $\bar\epsilon_t\, d(\tilde x_t, \tilde x_t^\ast)^2$ stands for
$\bar\epsilon_t\, d(x_t, \tilde x_t^\ast)^2$. This is how the step is formalized
([](#lem-riemannian-implicit-optimism-step)).
:::

In online learning a learner plays a point $\tilde x_t$ in every round $t$ and then sees a loss
function $\ell_t$; its *regret* against a comparator $u$ is
$\sum_t (\ell_t(\tilde x_t) - \ell_t(u))$. An *optimistic* method has, before it plays, a hint
function $\tilde\ell_t$ that is meant to predict $\ell_t$, and its regret is small when the
hints are good: it is bounded in terms of
$\|\nabla \ell_t(\tilde x_t) - \nabla \tilde\ell_t(\tilde x_t)\|^2$. On a manifold a
linearization of a geodesically convex function is not geodesically convex, so the method of
the paper is *implicit*: it does not linearize, and every update is a proximal step for a whole
function. Its regret bound has no constant that depends on the curvature. The second half of
the paper applies the method to both players of a min-max problem; the hint of each player is
the function seen with the previous point of the other player.

Throughout, $M$ is a geodesic space in the sense of the core, with the logarithm $\log_x y$,
the distance $d$ and the transport $\Gamma_x^y$. It satisfies the upper cosine inequality for a
lower curvature bound $\kappa_{\min} \le 0$ and the lower cosine inequality for an upper
curvature bound $\kappa_{\max} \le 0$; the results on inexact updates also use the Hessian
bound. The set $X \subseteq M$ is geodesically convex, and $\eta \gt 0$. A loss $\ell$ comes
with a field $g$ of tangent vectors, its gradient, and a hint $\tilde\ell$ with a field
$\tilde g$; convexity and smoothness are the first-order inequalities of the core. A
*proximal point* of $x$ over $X$ for a function $f$ is a minimizer over $X$ of
$y \mapsto f(y) + \tfrac{1}{2\eta} d(y, x)^2$.

## The method

RIOD keeps a secondary point $x_t$, which the hints do not influence. In round $t$ it plays an
approximate proximal point $\tilde x_t$ of $x_t$ for the hint $\tilde\ell_t$. After it has seen
the loss $\ell_t$, it moves the secondary point to an approximate proximal point $x_{t+1}$ of
$x_t$ for $\ell_t$.

```{prf:definition} A step of RIOD
:label: def-riemannian-implicit-optimism-step
:nonumber:

Let $\ell$ be a loss, $\tilde\ell$ a hint, $\eta \gt 0$ and $\varepsilon \ge 0$. A *step of
RIOD* from $x$ consists of proximal points $\tilde x^\ast$ and $x^{+\ast}$ of $x$ over $X$ for
$\tilde\ell$ and for $\ell$, and of points $\tilde x, x^+ \in X$ with

$$
\begin{aligned}
\tilde\ell(\tilde x) + \tfrac{1}{2\eta} d(\tilde x, x)^2
  & \le \tilde\ell(\tilde x^\ast) + \tfrac{1}{2\eta} d(\tilde x^\ast, x)^2
    + \varepsilon\, d(x, \tilde x^\ast)^2 , \\
\ell(x^+) + \tfrac{1}{2\eta} d(x^+, x)^2
  & \le \ell(x^{+\ast}) + \tfrac{1}{2\eta} d(x^{+\ast}, x)^2
    + \varepsilon\, d(x, x^{+\ast})^2 .
\end{aligned}
$$

The point $\tilde x$ is played, and $x^+$ is the next secondary point.
```

```{prf:definition} A run of RIOD
:label: def-riemannian-implicit-optimism-run
:nonumber:

A *run of RIOD* for losses $\ell_t$, hints $\tilde\ell_t$ and precisions $\varepsilon_t$,
$t = 0, 1, \dots$, consists of points $x_t$, $\tilde x_t^\ast$, $x_{t+1}^\ast$, $\tilde x_t$
with $x_0 \in X$ such that for every $t$ the points $\tilde x_t^\ast$, $x_{t+1}^\ast$,
$\tilde x_t$, $x_{t+1}$ are a step of RIOD from $x_t$ for $\ell_t$, $\tilde\ell_t$ and
$\varepsilon_t$.
```

```{prf:definition} A run of RIOD with exact updates
:label: def-riemannian-implicit-optimism-exact-run
:nonumber:

A *run of RIOD with exact updates* consists of points $x_t$, $\tilde x_t$ with $x_0 \in X$ such
that for every $t$ the point $\tilde x_t$ is a proximal point of $x_t$ over $X$ for
$\tilde\ell_t$ and $x_{t+1}$ is a proximal point of $x_t$ over $X$ for $\ell_t$.
```

A run is a relation between sequences. That proximal points exist is not proved here; on a
compact set they exist for continuous functions. The exact proximal points are part of a run,
because the precision of a step is measured against them, as in Algorithm 1 of the paper,
which does not compute them. Rounds are counted from zero here and from one in the paper.

## Proximal points

```{prf:lemma} The optimality condition with the gradient
:label: lem-riemannian-implicit-optimism-prox-optimality
:nonumber:

Let $M$ satisfy the upper cosine inequality. Let $h$ be smooth on $X$ with the gradient
$\tilde g$, and let $q$ be a proximal point of $x$ over $X$ for $h$. Then for all $y \in X$

$$
\frac1\eta \langle \log_q x, \log_q y \rangle \le \langle \tilde g(q), \log_q y \rangle .
$$
```

```{prf:lemma} Accuracy in value gives accuracy in distance
:label: lem-riemannian-implicit-optimism-prox-accuracy
:nonumber:

Let $f$ be geodesically convex on $X$, let $p$ be a proximal point of $z$ over $X$ for $f$, and
let $a \in X$ with

$$
f(a) + \frac{1}{2\eta}\, d(a, z)^2 \le f(p) + \frac{1}{2\eta}\, d(p, z)^2
  + \varepsilon\, d(z, p)^2 .
$$

Then $d(a, p)^2 \le 2 \eta \varepsilon\, d(z, p)^2$.
```

The first lemma is the first-order optimality condition of the constrained proximal problem,
in the form with the gradient of $h$. It is proved along the geodesic from $q$ to $y$: the
value of the proximal problem at the point with parameter $s$ is at least its value at $q$, and
by the smoothness of $h$ and the upper cosine inequality it is at most the value at $q$ plus
$s$ times the difference of the two sides plus a multiple of $s^2$. For the second lemma, the
proximal function grows around its minimizer $p$ by at least $\tfrac{1}{2\eta} d(p, \cdot)^2$,
because the squared distance is strongly convex for $\kappa_{\max} \le 0$
([core](../riemannian-optimization-core/index.md)). With $\bar\epsilon = 2 \eta \varepsilon$
the lemma says that the points of a step satisfy
$d(\tilde x, \tilde x^\ast)^2 \le \bar\epsilon\, d(x, \tilde x^\ast)^2$ and
$d(x^+, x^{+\ast})^2 \le \bar\epsilon\, d(x, x^{+\ast})^2$.

## Exact updates

```{prf:lemma} One step with exact updates
:label: lem-riemannian-implicit-optimism-step-exact
:nonumber:

Let $\ell$ be strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradient $g$, and let
$\tilde\ell$ be smooth on $X$ with the gradient $\tilde g$. Let $\tilde x$ and $x^+$ be
proximal points of $x$ over $X$ for $\tilde\ell$ and for $\ell$. Then for every $u \in X$

$$
\begin{aligned}
\ell(\tilde x) - \ell(u) & \le
  \langle g(\tilde x) - \tilde g(\tilde x), -\log_{\tilde x} x^+ \rangle \\
& \quad + \frac{1}{2\eta} \bigl( d(x, u)^2 - (1 + \mu\eta)\, d(x^+, u)^2
  - d(\tilde x, x^+)^2 - d(\tilde x, x)^2 \bigr) ,
\end{aligned}
$$

and

$$
\ell(\tilde x) - \ell(u) \le \frac{\eta}{2}\, \|g(\tilde x) - \tilde g(\tilde x)\|^2
  + \frac{1}{2\eta} \bigl( d(x, u)^2 - (1 + \mu\eta)\, d(x^+, u)^2 - d(\tilde x, x)^2 \bigr) .
$$
```

Three inequalities are added. The optimality of $x^+$ for the loss, with strong convexity and
the lower cosine inequality at $x^+$, and the optimality of $\tilde x$ for the hint, in the form
of the lemma above with $y = x^+$, with the lower cosine inequality at $\tilde x$, give

$$
\begin{aligned}
\ell(x^+) - \ell(u) & \le \frac{1}{2\eta} \bigl( d(x, u)^2 - (1 + \mu\eta)\, d(x^+, u)^2
  - d(x^+, x)^2 \bigr) , \\
\langle \tilde g(\tilde x), -\log_{\tilde x} x^+ \rangle & \le \frac{1}{2\eta}
  \bigl( d(x, x^+)^2 - d(\tilde x, x^+)^2 - d(\tilde x, x)^2 \bigr) .
\end{aligned}
$$

The convexity of the loss gives
$\ell(\tilde x) - \ell(x^+) \le \langle g(\tilde x), -\log_{\tilde x} x^+ \rangle$. The second
inequality of the lemma follows from
$\|v\|\, d \le \tfrac{\eta}{2} \|v\|^2 + \tfrac{1}{2\eta} d^2$.

```{prf:theorem} The regret with exact updates
:label: thm-riemannian-implicit-optimism-exact-regret
:nonumber:

Let the losses $\ell_t$ be strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradients
$g_t$, and let the hints $\tilde\ell_t$ be smooth on $X$ with the gradients $\tilde g_t$. For a
run of RIOD with exact updates, every $u \in X$ and every $N$,

$$
\sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u) \bigr)
  + \frac{\mu}{2} \sum_{t \lt N} d(x_{t+1}, u)^2
\le \frac{d(x_0, u)^2}{2\eta}
  + \frac{\eta}{2} \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
$$
```

```{prf:theorem} The dynamic regret with exact updates
:label: thm-riemannian-implicit-optimism-exact-dynamic
:nonumber:

In the same situation, let any two points of $X$ have distance at most $D$, and let
$u_0, u_1, \dots$ be points of $X$. Then for every $N$

$$
\begin{aligned}
& \sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u_t) \bigr)
  + \frac{\mu}{2} \sum_{t \lt N} d(x_{t+1}, u_t)^2 \\
& \qquad \le \frac{d(x_0, u_0)^2 + 2 D \sum_{t \lt N - 1} d(u_t, u_{t+1})}{2\eta}
  + \frac{\eta}{2} \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
\end{aligned}
$$
```

The inequalities of the steps are added. For a fixed comparator the squared distances
telescope. For moving comparators,
$d(x_{t+1}, u_{t+1})^2 - d(x_{t+1}, u_t)^2 \le 2 D\, d(u_t, u_{t+1})$, so the change of the
comparator costs the path length $\sum_t d(u_t, u_{t+1})$.

## Inexact updates

With inexact updates the inequality of a step has error terms. They are multiples of the two
squared distances $d(\tilde x^\ast, x^+)^2$ and $d(\tilde x^\ast, x)^2$, which the exact
analysis leaves over with negative sign, and of a free quantity $E \Delta$.

```{prf:definition} The constant of the error terms
:label: def-riemannian-implicit-optimism-constant
:nonumber:

For $\eta \gt 0$, $L$, $\kappa \le 0$, a relative precision $\bar\epsilon \lt \tfrac14$,
parameters $\Delta \gt 0$, $E \gt 0$ and a number $G \ge 0$,

$$
C = \frac{\bar\epsilon}{1 - 4\bar\epsilon} \Bigl( 9 + 8 \eta^2 L^2
  + \Delta^{-1} \bigl( 4 + 2 \eta\, G^2 (E^{-1} + 48 |\kappa| \eta) \bigr) \Bigr) .
$$
```

```{prf:lemma} One step with inexact updates
:label: lem-riemannian-implicit-optimism-step
:nonumber:

Let $M$ also satisfy the Hessian bound for $\kappa_{\min}$ and $\kappa_{\max}$. Let $\ell$ be
strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradient $g$, with $\mu \eta \le 1$,
and let $\tilde\ell$ be g-convex on $X$ with a gradient $\tilde g$ that is $L$-Lipschitz on
$X$. Consider a step of RIOD from $x$ with the precision $\varepsilon \ge 0$,
$\bar\epsilon = 2\eta\varepsilon \lt \tfrac14$, and let $0 \lt \Delta \le 1$, $E \gt 0$ and
$u \in X$. With the constant $C$ for $\bar\epsilon$, $\Delta$, $E$ and
$G = \|\tilde g(\tilde x)\|$,

$$
\begin{aligned}
\ell(\tilde x) - \ell(u) & \le
  \langle g(\tilde x) - \tilde g(\tilde x), -\log_{\tilde x} x^+ \rangle
  + \frac{1}{2\eta} \Bigl( d(x, u)^2 + \bigl( \Delta - 1 - \tfrac{\mu\eta}{2} \bigr)\,
    d(x^+, u)^2 \Bigr) \\
& \quad + \frac{1}{2\eta} \Bigl( \bigl( C - \tfrac34 \bigr)\, d(\tilde x^\ast, x^+)^2
  + (C - 1)\, d(\tilde x^\ast, x)^2 \Bigr) + \frac{E \Delta}{2} .
\end{aligned}
$$

If $C + \bar\epsilon \le \tfrac14$, then

$$
\ell(\tilde x) - \ell(u) \le \eta\, \|g(\tilde x) - \tilde g(\tilde x)\|^2
  + \frac{1}{2\eta} \Bigl( d(x, u)^2 + \bigl( \Delta - 1 - \tfrac{\mu\eta}{2} \bigr)\,
    d(x^+, u)^2 \Bigr) + \frac{E \Delta}{2} .
$$
```

The first inequality is display (16) of the paper, and the min-max method starts from it. Its
proof follows the paper. The three inequalities of the exact case are used at the exact
proximal points $\tilde x^\ast$ and $x^{+\ast}$, and then the points are exchanged for
$\tilde x$ and $x^+$:

- The gradient of the hint is moved from $\tilde x^\ast$ to $\tilde x$. This costs
  $L\, d(\tilde x^\ast, \tilde x)\, d(\tilde x^\ast, x^+)$, by the Lipschitz condition, and
  $\zeta_{\bar D}\, \|\tilde g(\tilde x)\|\, d(\tilde x, \tilde x^\ast)$, because the transported
  logarithm of $x^+$ is $\zeta_{\bar D}$-Lipschitz
  ([core](../riemannian-optimization-core/index.md)), with
  $\bar D = \max\{d(\tilde x, x^+), d(\tilde x^\ast, x^+)\}$. The constant is removed by
  $\zeta_{\bar D} \le 1 + \bar D \sqrt{|\kappa_{\min}|}$ and Young's inequality with the weight
  $E \Delta$; this is where $|\kappa_{\min}|$ and $E$ enter $C$.
- The distance $d(x^{+\ast}, u)$ is exchanged for $d(x^+, u)$ in two ways: with the weight
  $\Delta$ for the part that has to telescope, and by the triangle inequality for the part
  with the factor $\mu\eta$; see the errata.
- The distance $d(x, x^{+\ast})$ is bounded through the two distances from $\tilde x^\ast$,
  which gives the factor $1/(1 - 4\bar\epsilon)$.

The second inequality bounds the inner product by
$\eta \|v\|^2 + \tfrac{1}{4\eta} d(\tilde x, x^+)^2$ and uses the splitting of
$d(\tilde x, x^+)^2$ that is described in the errata.

```{prf:definition} The precision of RIOD
:label: def-riemannian-implicit-optimism-precision
:nonumber:

For a bound $D \gt 0$ on the diameter of $X$ and a bound $G$ on the norms of the gradients of
the hints, the precision of round $t = 0, 1, \dots$ is

$$
\varepsilon_t = \frac{1}{8\eta\, \max\bigl\{ 4,\; (t + 2)^2 \bigl( 15 + 8 \eta^2 L^2
  + 2 \eta^2 G^2 (D^{-2} + 48 |\kappa_{\min}|) \bigr) \bigr\}} .
$$
```

```{prf:lemma} The precision covers the errors
:label: lem-riemannian-implicit-optimism-precision
:nonumber:

For all $t$, $0 \le \varepsilon_t$ and $2 \eta \varepsilon_t \lt \tfrac14$. For
$\Delta = (t + 2)^{-2}$, $E = D^2/\eta$ and every $\gamma \in [0, G]$, the constant $C$ for
$\bar\epsilon = 2\eta\varepsilon_t$, $\Delta$, $E$ and $\gamma$ satisfies
$C + 2\eta\varepsilon_t \le \tfrac14$.
```

```{prf:theorem} The dynamic regret of RIOD
:label: thm-riemannian-implicit-optimism-dynamic-regret
:enumerator: 7

Let $M$ satisfy the three comparison inequalities for $\kappa_{\min} \le 0$ and
$\kappa_{\max} \le 0$. Let any two points of $X$ have distance at most $D$, $D \gt 0$. Let the
losses $\ell_t$ be strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradients $g_t$,
with $\mu\eta \le 1$. Let the hints $\tilde\ell_t$ be g-convex on $X$ with gradients
$\tilde g_t$ that are $L$-Lipschitz on $X$, and let $\|\tilde g_t(\tilde x_t)\| \le G$ for all
$t$. For a run of RIOD with the precisions $\varepsilon_t$, all points $u_0, u_1, \dots$ of $X$
and every $N$,

$$
\begin{aligned}
& \sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u_t) \bigr)
  + \frac{\mu}{4} \sum_{t \lt N} d(x_{t+1}, u_t)^2 \\
& \qquad \le \frac{2 D \sum_{t \lt N - 1} d(u_t, u_{t+1}) + 3 D^2}{2\eta}
  + \eta \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
\end{aligned}
$$
```

```{prf:theorem} The regret of RIOD
:label: thm-riemannian-implicit-optimism-regret
:enumerator: 1

In the same situation with g-convex losses, for every $u \in X$ and every $N$,

$$
\sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u) \bigr)
  \le \frac{3 D^2}{2\eta} + \eta \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
$$
```

The step inequality is used with $\Delta_t = (t + 2)^{-2}$ and $E = D^2/\eta$. The terms
$\tfrac{1}{2\eta} \Delta_t\, d(x_{t+1}, u_t)^2 + \tfrac12 E \Delta_t$ are at most
$\Delta_t D^2/\eta$, and $\sum_t \Delta_t \le 1$. With $d(x_0, u_0)^2 \le D^2$ this gives the
$3 D^2/(2\eta)$. The bound has no constant that depends on the curvature: the curvature
enters only the precision that the updates need. Theorem 1 is the case $\mu = 0$ with a fixed
comparator.

:::{admonition} Stronger than the paper
:class: tip

- **Theorem 1 with exact updates.** For exact updates the regret is at most
  $\tfrac{1}{2\eta} d(x_0, u)^2 + \tfrac{\eta}{2} \sum_t \|v_t\|^2$ with
  $v_t = g_t(\tilde x_t) - \tilde g_t(\tilde x_t)$, without a bound on the diameter of $X$ and
  without the Hessian bound
  ([](#thm-riemannian-implicit-optimism-exact-regret)). The paper states
  $\tfrac{3 D^2}{2\eta} + \eta \sum_t \|v_t\|^2$ for the method with inexact updates, which
  includes exact ones.
- **Theorem 7 with exact updates.** Likewise the dynamic regret with exact updates has
  $d(x_0, u_0)^2$ in place of $3 D^2$, $\tfrac{\eta}{2}$ in place of $\eta$ and
  $\tfrac{\mu}{2}$ in place of $\tfrac{\mu}{4}$, for every $\mu \ge 0$ and $\eta \gt 0$
  ([](#thm-riemannian-implicit-optimism-exact-dynamic)).
- **Theorems 1 and 7.** The losses need not be smooth: only their strong convexity with a
  gradient is used ([](#thm-riemannian-implicit-optimism-dynamic-regret)). The paper assumes
  that losses and hints are $L$-smooth.
- **Theorem 7.** The path length is $\sum_{t \lt N - 1} d(u_t, u_{t+1})$; the paper has one
  more term, $d(u_N, u_{N+1})$ in its numbering, for a comparator after the last round.
:::

:::{note}
**Differences from the paper.**

- *The setting.* The paper works on a Hadamard manifold with sectional curvature in
  $[\kappa_{\min}, 0]$. Here $M$ is a geodesic space with the upper cosine inequality for
  $\kappa_{\min}$, the lower cosine inequality for some $\kappa_{\max} \le 0$ and, for inexact
  updates, the Hessian bound, through which the transported logarithm is Lipschitz
  (Proposition 18 of the paper).
- *The set.* The paper assumes that $X$ is compact, which gives the proximal points. Here a
  run contains its exact proximal points, their existence is not proved, and $X$ is a
  geodesically convex set of diameter at most $D$.
- *Smoothness of the hints.* The paper defines $L$-smoothness by the quadratic upper bound and
  uses, in the proof of Theorem 7, that the gradient of the hint is $L$-Lipschitz. Here the
  hint is g-convex with an $L$-Lipschitz gradient, which implies the quadratic bound
  ([core](../riemannian-optimization-core/index.md)).
- *The constant $G$.* The precision of Algorithm 1 has a Lipschitz constant of the losses and
  hints on $X$. What the proof uses is a bound on the norm of the gradient of the hint at the
  played point, and this is the hypothesis here.
- *Rounds.* Rounds are counted from zero, so $(t + 2)^2$ stands where the paper has
  $(t + 1)^2$. The hint of the first round is arbitrary; the paper sets it to zero.
- *Gradients.* A function comes with a field of tangent vectors that satisfies the first-order
  inequalities. The optimality condition of a proximal point for the loss is used in the form
  with a subgradient of the constrained problem, so no gradient of the loss at the exact
  proximal point is needed.
:::

## Coverage

Covered in this part: Algorithm 1 as a relation, Theorem 1 and Theorem 7 with the precision of
the algorithm, the inequality of one round with exact and with inexact updates, and the
regret bounds for exact updates. Of the auxiliary results, Propositions 10, 12, 14 and 18,
Fact 15 and Corollary 16 are in the [core](../riemannian-optimization-core/index.md), in the
forms stated there.

Not covered yet: the min-max method RIODA (Lemma 8, Theorems 3 and 5, Proposition 9), and the
number of gradient evaluations that the updates need (Corollaries 2, 4 and 6, with
Propositions 11 and 22 to 24). Not covered: the existence of proximal points, and the
experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianOptimism/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-implicit-optimism.md
```
