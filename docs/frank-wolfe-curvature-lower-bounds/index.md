---
title: "Curvature-dependent lower bounds for Frank–Wolfe [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-curvature-lower-bounds.md
```

:::{note}
This entry formalizes results of the paper *Curvature-Dependent Lower Bounds for Frank-Wolfe* by
Jannis Halbey, Christophe Roux and Sebastian Pokutta [@halbey2026curvature]: its lower bounds for
every $p \ge 3$ (Theorems 4 and 5, with Propositions 13 and 14), including the boundary case
$p = 3$ through the fixed-point curve (Proposition 10) and the contraction of Lemma 12, and their
setting: the linear minimization oracle of $\ell^p$-balls (Lemma 6), confinement to a plane
(Proposition 3), one step in closed form (Proposition 7 and Corollary 8), the slow initialization
(Lemma 11) and the power transform (Proposition 15); numbers refer to the arXiv version.
:::

Frank–Wolfe converges at the rate $O(1/T)$ for smooth convex objectives over compact convex sets.
Over $p$-uniformly convex sets with a strongly convex objective, or one with a Hölderian error
bound, it accelerates to $O(T^{-p/(p-1)})$; see [Frank–Wolfe over uniformly convex
sets](../frank-wolfe-uniformly-convex-sets/index.md). The paper shows that for every $p \ge 3$ this
rate is tight, on the simplest possible instance: projecting $e_1$ onto the unit $\ell^p$-ball. The
lower bound is not a worst case over high-dimensional instances but one fixed problem in the plane
and one explicit starting point, from which Frank–Wolfe with exact line search converges no faster
than $T^{-p/(p-1)}$.

## The model problem

```{prf:definition} The model problem
:label: def-frank-wolfe-curvature-lower-bounds-model
:nonumber:

For $p \ge 1$, the unit ball of the $\ell^p$ norm in $\mathbb{R}^{n+2}$ is
$B_p = \{x : \sum_i |x_i|^p \le 1\}$. The objective $f(x) = \|x - e_1\|^2$, with the Euclidean norm,
projects $e_1$ onto $B_p$.
```

```{prf:proposition} The model problem
:label: prop-frank-wolfe-curvature-lower-bounds-model
:nonumber:

The objective $f$ is $2$-smooth and $2$-strongly convex, and $e_1$ is its unique minimizer over
$B_p$.
```

The derivative of $f$ at $x$ is $2\langle x - e_1, \cdot\rangle$, and for $a + b = 1$ the identity
$\|aX + bY\|^2 = a\|X\|^2 + b\|Y\|^2 - ab\|X - Y\|^2$ is strong convexity with constant $2$.

```{prf:proposition} $\ell^p$-balls are uniformly convex
:label: prop-frank-wolfe-curvature-lower-bounds-uniformly-convex
:nonumber:

For $p \ge 2$, $B_p \subset \mathbb{R}^d$ is $(\alpha, p)$-uniformly convex for the Euclidean norm
with $\alpha = 2^{1-p}(d+1)^{1-p/2}/p$: for $x, y \in B_p$, $\eta \in [0, 1]$ and $\|z\| = 1$, the
point $\eta x + (1-\eta) y + \eta(1-\eta)\alpha\|x - y\|^p z$ lies in $B_p$.
```

Clarkson's inequality $|(a+b)/2|^p + |(a-b)/2|^p \le (|a|^p + |b|^p)/2$ bounds the midpoint gap of
$t \mapsto |t|^p$ from below by $2^{-p}|a - b|^p$. Splitting a convex combination through the
midpoint turns this into the gap $2^{1-p}\eta(1-\eta)|a - b|^p$, and summed over the coordinates the
combination $m$ has $\sum_i |m_i|^p \le 1 - \delta$. By Minkowski's inequality and
$(1 - \delta)^{1/p} \le 1 - \delta/p$, a step of length $\delta/p$ in a direction of Euclidean
length one stays in $B_p$. Jensen's inequality compares $\sum_i |a_i|^p$ with $\|a\|^p$.

## Frank–Wolfe with exact line search

```{prf:definition} Frank–Wolfe with exact line search (Algorithm 1)
:label: def-frank-wolfe-curvature-lower-bounds-els
:nonumber:

A run on the feasible set $C$ consists of iterates $x_t$, atoms $v_t \in C$ that minimize
$\langle \nabla f(x_t), \cdot\rangle$ over $C$, and step sizes $\gamma_t \in [0, 1]$ that minimize
$f(x_t + \gamma(v_t - x_t))$ over $\gamma \in [0, 1]$, with $x_0 \in C$ and
$x_{t+1} = x_t + \gamma_t(v_t - x_t)$. Ties may be broken arbitrarily.
```

These are the runs with exact line search of [the core](../frank-wolfe-core/index.md).

```{prf:definition} The vertex of Lemma 6
:label: def-frank-wolfe-curvature-lower-bounds-lmo-vertex
:nonumber:

For $p > 1$, $q = p/(p-1)$ and $g \in \mathbb{R}^d$, the vertex $v(g)$ has the coordinates
$v(g)_i = -\operatorname{sign}(g_i)\,|g_i|^{q-1}/\|g\|_q^{q-1}$.
```

```{prf:lemma} The linear minimization oracle of $B_p$
:label: lem-frank-wolfe-curvature-lower-bounds-lmo
:enumerator: 6

For $p > 1$ and $g \neq 0$, the vertex $v(g)$ lies in $B_p$, attains
$\langle g, v(g)\rangle = -\|g\|_q$, and is the unique minimizer of $\langle g, \cdot\rangle$ over
$B_p$.
```

Hölder's inequality gives $\langle g, w\rangle \ge -\|g\|_q\|w\|_p \ge -\|g\|_q$ on $B_p$, and
$(q-1)p = q$ shows that $v(g)$ lies on the unit sphere of $\ell^p$ and attains the bound. The
midpoint of two minimizers is a minimizer. If they differed, strict convexity of $t \mapsto |t|^p$
would put the midpoint in the interior of $B_p$, where scaling it up decreases
$\langle g, \cdot\rangle$ further.

```{prf:proposition} Confinement
:label: prop-frank-wolfe-curvature-lower-bounds-confinement
:enumerator: 3

For $p > 1$, every run of Frank–Wolfe with exact line search for the model problem that starts in
the plane spanned by $e_1$ and $e_2$ stays in this plane.
```

Away from $e_1$, the atom is the vertex of Lemma 6 for the gradient $2(x_t - e_1)$, and it has the
support of the gradient. At $e_1$ the gradient vanishes and every point of $B_p$ is an atom, but
exact line search does not move.

```{prf:proposition} Short steps
:label: prop-frank-wolfe-curvature-lower-bounds-short-step
:nonumber:

For $x \neq v$ with $\langle \nabla f(x), x - v\rangle \ge 0$, the short step
$\min\{1, \langle \nabla f(x), x - v\rangle/(2\|x - v\|^2)\}$, with the smoothness constant $2$, is
the unique minimizer of $f$ on the segment from $x$ to $v$. So Frank–Wolfe with short steps and with
exact line search run identically for the model problem.
```

On the segment, $f$ is the quadratic $f(x) + s\langle \nabla f(x), v - x\rangle + s^2\|v - x\|^2$,
whose curvature is exactly the smoothness constant: the objective is isotropic.

## One step in the plane

In the plane, write $x = (1 - u)e_1 + we_2$ with $u > 0$, and let $q = p/(p-1)$,
$M = (u^q + |w|^q)^{1/q}$, $v_1 = u^{q-1}/M^{q-1}$,
$v_2 = -\operatorname{sign}(w)\,|w|^{q-1}/M^{q-1}$, $d_1 = v_1 - 1 + u$, $d_2 = v_2 - w$ and
$\gamma_\star = (M - u + u^2 + w^2)/(d_1^2 + d_2^2)$.

```{prf:proposition} One step in closed form
:label: prop-frank-wolfe-curvature-lower-bounds-one-step
:enumerator: 7

Let $p > 1$ and $u > 0$. The atom at $(1 - u)e_1 + we_2$ is $v_1e_1 + v_2e_2$,
$ud_1 - wd_2 = M - u + u^2 + w^2$, and $\gamma_\star > 0$. If $\gamma_\star \le 1$, every exact line
search step from this point has the step size $\gamma_\star$ and moves to $(1 - u')e_1 + w'e_2$ with
$u' = u - \gamma_\star d_1$ and $w' = w + \gamma_\star d_2$.
```

The gradient is $(-2u, 2w)$ with $\|\cdot\|_q = 2M$, so Lemma 6 gives the atom, and
$uv_1 - wv_2 = (u^q + |w|^q)/M^{q-1} = M$. The unconstrained step size is
$(ud_1 - wd_2)/(d_1^2 + d_2^2)$. It does not exceed $1$ in this model: write $r=e_1-x$ and
$d=v-x$. The oracle can compare with $e_1\in B_p$, so $\langle r,e_1-v\rangle\le0$. Thus
$\langle r,d\rangle-\|d\|^2=\langle e_1-v,r\rangle-\|e_1-v\|^2\le0$.

```{prf:corollary} The ratio identity
:label: cor-frank-wolfe-curvature-lower-bounds-ratio
:enumerator: 8

For $p > 1$, $u > 0$ and $w \neq 0$, the number $P = |w|(1 - v_1) + u|v_2|$ is positive,
$u' = |d_2|P/(d_1^2 + d_2^2)$ and $|w'| = |d_1|P/(d_1^2 + d_2^2)$. In particular $w' \neq 0$ if
$d_1 \neq 0$, and $|w'|/u' = |d_1|/|d_2|$.
```

Write $w = s|w|$ with $s = \pm 1$. Then $v_1 \lt 1$, $v_2 = -s|v_2|$, $wd_1 + ud_2 = -sP$ and
$d_2 = -s|d_2|$, and the closed form of $\gamma_\star$ gives $u' = d_2(wd_1 + ud_2)/(d_1^2 + d_2^2)$
and $w' = d_1(wd_1 + ud_2)/(d_1^2 + d_2^2)$.

## The slow start

In the scaled variable $y = |w|/u^{1+\alpha}$ with $\alpha = (p-1)/p$, one step maps $y$ to
$\Phi(u, y) = F(y) + uG(y) + O(u^\kappa)$, where $F(y) = y^{-(q-1)} - y/p$ and $\kappa = 2\alpha$
(Lemma 9). The fixed point of $F$ is $C_p = (p/(p+1))^{1/q}$, and the fixed points of
$\Phi(u, \cdot)$ form a slow curve $y^*(u) = C_p + D_pu + O(u^\kappa)$ (Proposition 10). The paper
starts on its first-order approximation.

```{prf:definition} The slow initialization
:label: def-frank-wolfe-curvature-lower-bounds-slow-start
:nonumber:

For $u_0 > 0$, $x_0 = (1 - u_0)e_1 + (C_p + D_pu_0)\,u_0^{1+\alpha}e_2$ with
$C_p = (p/(p+1))^{1/q}$, $D_p = C_p(p-1)(3p+1)/(2p(p+1)^2)$ and $\alpha = (p-1)/p$.
```

```{prf:lemma} The slow start is feasible
:label: lem-frank-wolfe-curvature-lower-bounds-slow-start
:enumerator: 11

For $p > 1$ there is $u_{\mathrm{feas}} > 0$ such that $x_0$ lies in the interior of $B_p$ for all
$u_0 \in (0, u_{\mathrm{feas}}]$.
```

For $u_0 \le 1$, $(1 - u_0)^p \le 1 - u_0$, while the second coordinate contributes at most
$Ku_0^{2p-1}$ with $K = (|C_p| + |D_p|)^p$. This is less than $u_0$ once $Ku_0^{2p-2} \lt 1$.

## Hölderian error bounds

The lower bound transfers to objectives with a Hölderian error bound by a power transform.

```{prf:definition} The objective of Theorem 5
:label: def-frank-wolfe-curvature-lower-bounds-heb-objective
:nonumber:

For $\mu > 0$ and $\theta \in (0, 1/2]$,
$g(x) = \mu^{-1/\theta}\|x - e_1\|^{1/\theta} = \mu^{-1/\theta} f(x)^{1/(2\theta)}$.
```

```{prf:proposition} The power transform
:label: prop-frank-wolfe-curvature-lower-bounds-power
:enumerator: 15

For $\mu > 0$ and $\theta \in (0, 1/2]$, on every feasible set, a sequence is a run of Frank–Wolfe
with exact line search for $g$ if and only if it is one for $f$.
```

With $r = 1/(2\theta) \ge 1$, the derivative of $g$ is $\mu^{-1/\theta}rf^{r-1}$ times that of $f$.
This factor is positive away from $e_1$, where the derivative of $f$ vanishes, so both objectives
have the same atoms. Since $s \mapsto s^r$ increases on $[0, \infty)$, they have the same exact line
search steps.

```{prf:proposition} The objective of Theorem 5
:label: prop-frank-wolfe-curvature-lower-bounds-heb
:nonumber:

For $p \ge 1$, $\mu > 0$ and $\theta \in (0, 1/2]$, $g$ has the unique minimizer $e_1$ over $B_p$
and satisfies the $(\mu, \theta)$-Hölderian error bound, with equality:
$\|x - e_1\| = \mu(g(x) - g(e_1))^\theta$.
```

## The lower bounds

In the scaled variables, all quantities of one step are explicit in $(u, y)$ with
$|w| = yu^{1+\alpha}$: $v_1 = (1 + y^qu)^{-1/p}$, $d_1 = uD_1$, $\gamma_\star = u^\kappa N/D$ and
$y' = \Phi(u, y) = D_1/(y^{q-1}v_1(1 + E)(1 - \eta)^\alpha)$, where $D_1$, $E$, $N$, $D$ and
$\eta = \gamma_\star D_1$ are explicit. Along sequences $u_k \to 0$ and $y_k \to y_0 > 0$,
$D_1 \to 1 - y_0^q/p$, $E \to 0$, $\gamma_\star \to 0$ and $\Phi(u_k, y_k) \to F(y_0)$, the
continuous part of Lemma 9, and compactness makes these limits uniform on compact intervals.

```{prf:proposition} Tracking the slow regime
:label: prop-frank-wolfe-curvature-lower-bounds-tracking
:enumerator: 13

Let $p \ge 3$. For every small $u_0 > 0$, every run of Frank–Wolfe with exact line search for the
model problem from the slow start stays in the plane of $e_1$ and $e_2$ with $u_t = 1 - x_{t,1} > 0$
and $x_{t,2} \neq 0$, $u_t \to 0$, and the scaled variable $y_t = |x_{t,2}|/u_t^{1+\alpha}$ tends to
$C_p$.
```

For $p > 3$, the fixed point $C_p$ of $F$ has $|F'(C_p)| = 2/(p-1)$, which is less than one. So $F$
is a contraction with factor $\lambda = (p+1)/(2(p-1))$ on a small interval $J$ around $C_p$. For
small $u$ the map $\Phi(u, \cdot)$ is within $(1 - \lambda)$ times the radius of $J$ of $F$, so it
maps $J$ into itself. The decrement $u_t - u_{t+1} = u_t\eta_t$ is at least a constant times
$u_t^{1+\kappa}$, so $u_t \to 0$. Then the perturbation of $F$ vanishes, and
$|y_{t+1} - C_p| \le \lambda|y_t - C_p| + o(1)$ gives $y_t \to C_p$.

```{prf:proposition} The contraction law
:label: prop-frank-wolfe-curvature-lower-bounds-contraction
:enumerator: 14

Let $p \ge 3$. Along such a run, the residual $r_t = \|x_t - e_1\|$ satisfies
$1 - r_{t+1}/r_t = 2C_p^2\,r_t^\kappa(1 + o(1))$, where $\kappa = 2(p-1)/p$.
```

Exact line search on the quadratic decreases $h = r^2 = u^2 + w^2$ by
$(M - u + u^2 + w^2)^2/(d_1^2 + d_2^2)$, that is $h' = h(1 - u^\kappa R)$ with
$R = N^2/((1 + y^2u^\kappa)D)$. As $u_t \to 0$ and $y_t \to C_p$, $R$ tends to
$(\alpha C_p^q + 1)^2/C_p^{2q-2} = 4C_p^2$.

```{prf:theorem} The lower bound
:label: thm-frank-wolfe-curvature-lower-bounds-lower-bound
:enumerator: 4

Let $p \ge 3$. For every small $u_0 > 0$, the slow start lies in $B_p$, and every run of Frank–Wolfe
with exact line search for the model problem started there satisfies

$$
(f(x_T) - f(e_1))\,T^{p/(p-1)} \to \Big(\frac{p+1}{p}\Big)^2
  \Big(\frac{p}{4(p-1)}\Big)^{p/(p-1)}
$$

as $T \to \infty$; in particular $f(x_T) - f(e_1) \ge c\,T^{-p/(p-1)}$ for some $c > 0$ and all
$T \ge 1$. Since short steps are exact line search steps here, the same holds for Frank–Wolfe with
short steps.
```

The quantity $\psi_t = h_t^{-\alpha}$ grows by $\psi_t((1 - u_t^\kappa R_t)^{-\alpha} - 1)$, which
tends to $4\alpha C_p^2$. By Cesàro's theorem, $\psi_T/T$ has the same limit, so $h_TT^{1/\alpha}$
tends to $(4\alpha C_p^2)^{-1/\alpha}$, and $1/\alpha = p/(p-1)$. This order matches the upper bound
of Theorem 2.10 of [Frank–Wolfe over uniformly convex
sets](../frank-wolfe-uniformly-convex-sets/index.md) for $\theta = 1/2$, since $B_p$ is
$p$-uniformly convex.

```{prf:theorem} The lower bound under a Hölderian error bound
:label: thm-frank-wolfe-curvature-lower-bounds-heb-lower-bound
:enumerator: 5

Let $p \ge 3$, $\mu > 0$ and $\theta \in (0, 1/2]$. For every small $u_0 > 0$, every run of
Frank–Wolfe with exact line search for $g$ from the slow start satisfies

$$
(g(x_T) - g(e_1))\,T^{p/(2\theta(p-1))} \to \mu^{-1/\theta}
  \Big(\frac{p+1}{p}\Big)^{1/\theta} \Big(\frac{p}{4(p-1)}\Big)^{p/(2\theta(p-1))};
$$

in particular $g(x_T) - g(e_1) \ge c\,T^{-p/(2\theta(p-1))}$ for some $c > 0$ and all $T \ge 1$.
```

By Proposition 15 the runs for $g$ are the runs for $f$, and
$g(x_T)\,T^{p/(2\theta(p-1))} = \mu^{-1/\theta}(f(x_T)\,T^{p/(p-1)})^{1/(2\theta)}$.

### The boundary case $p = 3$

For $p = 3$, $F'(C_3) = -1$: the limit map alone does not attract, and numerically $C_3$ is even
weakly repelling for $F \circ F$. The attraction comes from the first-order term in $u$, and the
proof follows the fixed point of $\Phi(u, \cdot)$ instead of $C_3$. Here $q = 3/2$, $\alpha = 2/3$
and $\kappa = 4/3$, and with $c = (1 + y^{3/2}u)^{1/3}$ the removable singularities of the step
disappear: the one-step map factors as $\Phi = \Phi_0 R$ with

$$
\Phi_0(u, y) = y^{-1/2}c - \frac{y}{c^2 + c + 1}, \qquad R = \frac{1}{(1 + E)(1 - \eta)^{2/3}},
$$

where $R$ is a smooth function of $(u^{4/3}, u, y)$ with $R = 1 + O(u^{4/3})$. Moreover
$\Phi_0 - F = u\Gamma_v$ and $\partial_y\Phi_0 = F' + u\Gamma_d$ exactly, with explicit
$\Gamma_v \in [0, 1]$ and $\Gamma_d \ge 1/4$ on $J_3 = [(3/5)^{2/3}, (9/10)^{2/3}]$, the interval
where $y^{3/2} \in [3/5, 9/10]$, which contains $C_3$.

- **Lemma 12.** Since $F'$ increases and $F'(C_3) = -1$, $\partial_y\Phi_0 \in [-1 + u/4, -3/4]$
  to the right of $C_3$. With the bounds on $R$, $\Phi(u, \cdot)$ contracts by the factor
  $1 - u/8$ on $[C_3, (9/10)^{2/3}]$, and it decreases with slope at most $-1/2$ on all of $J_3$.
- **Proposition 10.** For small $u$, $\Phi(u, \cdot) - \mathrm{id}$ changes sign on $J_3$ and
  decreases strictly, so it has a unique zero $y^*(u)$ there. The curve $y^*$ is Lipschitz, and
  with the slope $s \to F'(C_3) = -1$ of $F$ at $C_3$ the fixed-point equation
  $(y^* - C_3)(1 - s) = u\Gamma_v R + F(y^*)(R - 1)$ gives
  $(y^*(u) - C_3)/u \to \Gamma_v(1, C_3^{1/2})/2 = D_3 = 5C_3/24$.
- **Proposition 13.** The tube $|y - y^*(u)| \le D_3u/2$ lies in $[C_3, (9/10)^{2/3}]$ for small
  $u$ and contains the slow start $y_0 = C_3 + D_3u_0$. One step gains $D_3u^2/16$ from the
  contraction and loses at most $O(u^{7/3})$ to the drift of $y^*$ and the shrinking of the tube,
  so every iterate stays in the tube. Then $u_t \to 0$ as for $p > 3$, and
  $|y_t - C_3| \le 2D_3u_t \to 0$.

The rate argument of Proposition 14 and Theorems 4 and 5 uses only $u_t \to 0$ and $y_t \to C_p$,
so it applies unchanged.

## The slow regime in the plane

The widget runs Frank–Wolfe with exact line search on $B_p$ in the plane of $e_1$ and $e_2$. The
red run starts at the slow start. The green run starts at a point $x_0$ of your choice: click or
drag in the left panel. The chart "scaled gap" shows $h_t\,t^{p/(p-1)}$ for the primal gap
$h_t = f(x_t) - f(e_1)$ on log–log axes, with the limit of Theorem 4 as the dashed level. The chart
"tracking" shows the scaled variable $y_t$ with the level $C_p$ of Proposition 13. The chart
"primal gap" shows the runs from the slow starts for all exponents together, between the rates
$1/t$ and $1/t^2$.

```{anywidget} ./widgets/cv.mjs
:css: ./widgets/cv.css
{"p": 4, "u0": 0.1, "chart": "scaled", "zoom": "ball", "ux": -0.5, "uy": 0.6}
```

Things to try:

- **Your own starting point.** For $p \gt 3$ the run from $x_0$ typically reaches the level of
  Theorem 4 as well; the line below the charts reports it. In the limit $u \to 0$ one step
  multiplies a deviation of $y$ from $C_p$ by $F'(C_p) = -2/(p-1)$, so the slow regime attracts
  nearby runs. The theorems claim the rate only from the slow start.
- **The exponent.** The rate $t^{-p/(p-1)}$ moves from $t^{-3/2}$ at $p = 3$ toward $t^{-1}$ as $p$
  grows and the ball becomes flatter at $e_1$. The chart "primal gap" shows the slopes.
- **The boundary case.** For $p = 3$ the multiplier is $-1$. The runs still track the slow regime,
  but $y_t$ approaches $C_3$ slowly: see the chart "tracking".
- **Below three.** For $p = 2.5$ the multiplier has modulus $4/3$ and the slow regime repels: the
  run from the slow start leaves it within a few dozen steps and then converges faster than
  $t^{-p/(p-1)}$. The tracking argument of Proposition 13 needs $p \ge 3$. For $p = 2$, the
  Euclidean ball, the multiplier is $-2$ and the formula of Theorem 4 gives $9/16$. Slow runs exist
  there too, with exactly this level, but they have to be built backward for each horizon: see
  [Lower bounds for Frank–Wolfe on strongly convex sets](../frank-wolfe-strongly-convex-lower-bound/index.md).

:::{admonition} Stronger than the paper
:class: tip

- **Lemma 11.** The slow start is interior for all sufficiently small $u_0>0$ for every
  $p>1$, rather than just $p\ge3$ ([](#lem-frank-wolfe-curvature-lower-bounds-slow-start)).
  The slow-trajectory theorem still requires $p\ge3$.
- **Proposition 15.** The power transform preserves exact-line-search runs over any
  feasible set, not just the $\ell^p$-ball
  ([](#prop-frank-wolfe-curvature-lower-bounds-power)).
:::

:::{note}
**Differences from the paper.**
- The setting is $\mathbb{R}^{n+2}$ with the Euclidean norm, for every $n \ge 0$; the paper works in
  $\mathbb{R}^2$ after Proposition 3. Runs may break ties arbitrarily.
- The uniform convexity of $\ell^p$-balls, which the paper cites, is proved, with an explicit
  constant.
- Proposition 7 includes $\gamma_\star\le1$ as an explicit hypothesis for the unclipped step.
  In the model problem it follows from the oracle comparison with $e_1$ as above.
- Theorems 4 and 5 and Propositions 13 and 14 are proved for every $p \ge 3$, for every small
  $u_0$ and every run. For $p > 3$ the proof uses only the limits of the one-step map, the
  continuous part of Lemma 9: the limit map $F$ is a contraction near $C_p$, which gives an
  invariant interval directly, without the fixed-point curve of Proposition 10.
- For $p = 3$ the proof avoids the derivative expansions of Lemma 9. The factorization
  $\Phi = \Phi_0R$ gives the derivative of $\Phi_0$ in closed form, and $R$ is handled by Lipschitz
  bounds from its smoothness on compact boxes. The contraction of Lemma 12 holds on all of
  $[C_3, (9/10)^{2/3}]$, not only on a tube of width $K_0u^{4/3}$ around $y^*(u)$, with the
  explicit factor $1 - u/8$. So a tube of width $D_3u/2$ and the first-order behavior
  $(y^*(u) - C_3)/u \to D_3$ suffice, and the expansion $y^*(u) = C_3 + D_3u + O(u^{4/3})$ of
  Proposition 10 is not needed.
:::

## Coverage

This entry covers Theorems 4 and 5 and Propositions 13 and 14 for every $p \ge 3$, Lemma 6,
Propositions 3, 7 and 15, Corollary 8, Lemma 11, the model problem, short steps, the uniform
convexity of $\ell^p$-balls and the objective of Theorem 5. For $p = 3$, Proposition 10 to first
order and Lemma 12 are proved as steps of the proof of Proposition 13, without statements of their
own. Not covered are the derivative expansions of Lemma 9, which the proofs avoid, the expansion of
Proposition 10 to order $u^\kappa$, and the numerical experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWCurvatureLB/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-curvature-lower-bounds.md
```
