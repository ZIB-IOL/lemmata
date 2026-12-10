---
title: Lower bounds for Frank–Wolfe on strongly convex sets [formalization]
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-strongly-convex-lower-bound.md
```

:::{note}
This entry formalizes results of the paper *Lower bounds for Frank–Wolfe on strongly convex sets* by
Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux, Bartolomeo Stellato and Sebastian Pokutta
[@halbey2026lower]: the dynamics of Frank–Wolfe with exact line search on the projection onto the
Euclidean unit ball (Lemma 1, Propositions 2–5), the forward and backward dynamics of residuals and
contraction factors (Definitions 7 and 10, Lemmas 8, 9 and 11–15), and the lower bound (Theorem 6,
Corollaries 16 and 17); numbers refer to the arXiv version.
:::

On strongly convex sets, Frank–Wolfe converges at the rate $O(1/\sqrt{\varepsilon})$ uniformly, and
linearly if the optimum lies in the interior or the gradient stays away from zero. The paper shows
that the uniform rate cannot be improved, on the simplest possible instance: projecting a point $p$
of the unit sphere onto the Euclidean unit ball. Objective and set are smooth and strongly convex,
with matching constants, and yet Frank–Wolfe with exact line search can need
$\Omega(1/\sqrt{\varepsilon})$ iterations.

## The model problem

Let $H$ be a real inner product space, $p \in H$ with $\|p\| = 1$, and minimize $f(x) = \|x - p\|^2$
over $B = \{x : \|x\| \le 1\}$. Runs are the runs with exact line search of
[the core](../frank-wolfe-core/index.md), as in the
[curvature entry](../frank-wolfe-curvature-lower-bounds/index.md); on this quadratic objective exact
line search and short steps coincide.

```{prf:definition} The model problem
:label: def-frank-wolfe-strongly-convex-lower-bound-objective
:nonumber:

The objective is $f(x) = \|x - p\|^2$, minimized over the unit ball.
```

```{prf:definition} The oracle of the ball
:label: def-frank-wolfe-strongly-convex-lower-bound-lmo
:nonumber:

For $x \ne p$, the oracle vertex is $v(x) = -(x - p)/\|x - p\|$.
```

```{prf:lemma} The oracle of the ball
:label: lem-frank-wolfe-strongly-convex-lower-bound-lmo
:nonumber:

For $x \ne p$, $v(x)$ is the unique minimizer of $\langle x - p, \cdot \rangle$ over the unit ball.
```

```{prf:lemma} Invariant subspace
:label: lem-frank-wolfe-strongly-convex-lower-bound-subspace
:enumerator: 1

The iterates of every Frank–Wolfe run on the model problem, with any step sizes, lie in the span of
$p$ and $x_0$ until they reach $p$.
```

```{prf:proposition} Two-step termination
:label: prop-frank-wolfe-strongly-convex-lower-bound-two-step
:enumerator: 2

From every starting point $x_0 \ne p$ in the ball, the step sizes $\gamma_0 = r_0/(r_0 + 1)$ and
$\gamma_1 = 1$ reach $p$ in two iterations.
```

The first step lands on $p/(1 + r_0)$, collinear with $p$, where the oracle returns $p$ itself. So
any lower bound on this problem needs a step-size rule.

## One step with exact line search

Write $r = \|x_t - p\|$ for the residual and $\theta = \langle x_t - p, p \rangle / r \in [-1, 1]$
for the cosine of the angle at $p$.

```{prf:lemma} One exact step
:label: lem-frank-wolfe-strongly-convex-lower-bound-step
:nonumber:

For $x_t \ne p$, let $D = (1 + r)^2 + 2(1 + r)\theta + 1$. Then $D \gt 0$, the step size is
$\gamma_t = r(1 + r + \theta)/D$, and

$$
\|x_{t+1} - p\|^2 = \frac{r^2 (1 - \theta^2)}{D}, \qquad
\langle x_{t+1} - p, p \rangle = -\frac{1 + r}{r} \|x_{t+1} - p\|^2 .
$$
```

Along the direction $d = v(x_t) - x_t$, the objective is the quadratic
$r^2 - 2\gamma r(1 + r + \theta) + \gamma^2 D$ with $D = \|d\|^2 \ge r^2$. Its minimizer lies in
$(0, 1]$ because $(2 + r)(1 + \theta) \ge 0$, and exact line search must take it, because the
quadratic exceeds its minimum by $D(\gamma - \gamma^\star)^2$.

```{prf:proposition} The upper bound
:label: prop-frank-wolfe-strongly-convex-lower-bound-upper
:enumerator: 3

Along every run, $r_{t+1} \le r_t/(1 + r_t)$, hence
$f(x_t) - f(p) = r_t^2 \le (r_0/(1 + t r_0))^2 = 1/(t + 1/r_0)^2$.
```

By Cauchy–Schwarz, $\frac{1 + r_t}{r_t} r_{t+1}^2 = |\langle x_{t+1} - p, p \rangle| \le r_{t+1}$.
This is the uniform rate $O(1/\sqrt{\varepsilon})$ of Garber and Hazan on this instance.

## The forward dynamics

Eliminating the angle, the residual $r_t$ and the contraction factor $s_t = r_{t+1}/r_t$ determine
the next contraction factor.

```{prf:definition} Forward dynamics
:label: def-frank-wolfe-strongly-convex-lower-bound-forward
:enumerator: 7

The forward dynamics are
$F(r, s) = \left(rs, \sqrt{\frac{1 - (1+r)^2 s^2}{2 - 2s - (2+r) r s^2}}\right)$.
```

```{prf:definition} The domain M
:label: def-frank-wolfe-strongly-convex-lower-bound-domain
:nonumber:

$M$ consists of the pairs with $0 \lt r \le 1$, $0 \le s \le 1/(1 + r)$, or with $1 \lt r \le 2$,
$0 \le s \le \sqrt{(2 - r)/4}$.
```

```{prf:proposition} Forward dynamics
:label: prop-frank-wolfe-strongly-convex-lower-bound-forward
:enumerator: 4

Along every run, if $x_t$ and $x_{t+1}$ differ from $p$, then $F(r_t, s_t) = (r_{t+1}, s_{t+1})$.
```

The step from $x_t$ gives $\theta_{t+1} = -(1 + r_t) s_t$. Inserting it into the closed form of the
step from $x_{t+1}$, with $r_{t+1} = r_t s_t$, turns $1 - \theta_{t+1}^2$ into
$1 - (1 + r_t)^2 s_t^2$ and $D$ into $2 - 2s_t - (2 + r_t) r_t s_t^2$.

```{prf:proposition} Jump characterization
:label: prop-frank-wolfe-strongly-convex-lower-bound-jump
:enumerator: 5

If $s_{t+1} \lt 1/2$, then $s_t \gt 1/(1 + r_t)^2$; if moreover $r_t \lt \sqrt 2 - 1$, then
$s_t \gt s_{t+1}$.
```

So fast progress comes in jumps that need a slow step before them, which motivates the search for
trajectories with increasing contraction factors.

```{prf:lemma} The forward dynamics preserve M
:label: lem-frank-wolfe-strongly-convex-lower-bound-well-defined
:enumerator: 8

On $M$ the radicand of $F$ is nonnegative with a positive denominator, and $F$ maps the points of
$M$ with $s \gt 0$ into $M$.
```

The denominator decreases in $s$ to $r^2/(1 + r)^2$ at $s = 1/(1 + r)$, and the bound
$s_+ \le 1/(1 + r_+)$ is the perfect square
$(2 - 2s - (2+r)rs^2) - (1 + rs)^2 (1 - (1+r)^2 s^2) = (1 - (1+r)s(1+rs))^2$.

```{prf:lemma} Reconstruction
:label: lem-frank-wolfe-strongly-convex-lower-bound-reconstruction
:enumerator: 9

In a space with orthonormal $p, q$, every $(r, s) \in M$ is realized: there is $x$ in the ball with
$\|x - p\| = r$ such that every run from $x$ has $\|x_1 - p\| = sr$.
```

Take $\theta = -s^2(1+r) - \sqrt{(1 - s^2)(1 - s^2(1+r)^2)}$, a root of $s^2 D = 1 - \theta^2$, and
$x = p + r(\theta p + \sqrt{1 - \theta^2}\, q)$. Then $\theta \ge -1$ by the inequality of
arithmetic and geometric means twice, and $\theta \le -r/2$, that is, $x$ lies in the ball. If
$s^2(1 + r) \lt r/2$, this follows from the identity
$(1 - s^2)(1 - s^2(1+r)^2) - (r/2 - s^2(1+r))^2 = 1 - r^2/4 - s^2(2 + r)$, which is nonnegative on
$M$.

## The backward dynamics

The forward dynamics are not injective, and inverting them means solving a quadratic equation.
Choosing the root that stays on the slow trajectory gives the backward dynamics, and the lower bound
is built backward: start close to the optimum on the slow trajectory and run the backward dynamics
until the residual is large.

```{prf:definition} Backward dynamics
:label: def-frank-wolfe-strongly-convex-lower-bound-backward
:enumerator: 10

With $X(r, s) = (1 + r)s^2 - r$ and $Y(r, s) = \sqrt{(1 - s^2)(1 - (1+r)^2 s^2)}$, the backward
dynamics are $G(r, s) = \left(\frac{r}{X + Y}, X + Y\right)$.
```

```{prf:definition} The domain of the backward dynamics
:label: def-frank-wolfe-strongly-convex-lower-bound-backward-domain
:nonumber:

$\widetilde M$ consists of the pairs with $0 \lt r \le 1/3$ and $0 \le s \le 1/(1 + r)$.
```

```{prf:lemma} The backward dynamics are defined
:label: lem-frank-wolfe-strongly-convex-lower-bound-backward-bound
:enumerator: 11

On $\widetilde M$ the radicand of $Y$ is nonnegative and $X + Y \ge 5/12$.
```

With $K = 1/(1 + r) - (1 + r)s^2 \ge 0$, the identity $Y^2 - K^2 = (1 - (1+r)^2 s^2)(1 - 1/(1+r)^2)$
gives $Y \ge K$, so $X + Y \ge 1/(1 + r) - r \ge 3/4 - 1/3$.

```{prf:lemma} The backward step
:label: lem-frank-wolfe-strongly-convex-lower-bound-backward-inverse
:enumerator: 12

The backward dynamics map $\widetilde M$ into $M$, and $F(G(r, s)) = (r, s)$ on $\widetilde M$.
```

Since $Y \le 1 - (1 + r)s^2$, the new contraction factor $s' = X + Y$ is at most $1 - r$, which
places $G(r, s)$ in $M$. Squaring $s' - X = Y$ gives
$1 - (1 + r')^2 s'^2 = s^2 \left(2 - 2s' - (2 + r') r' s'^2\right)$ for $r' = r/s'$, which says that
$F$ returns $s$.

```{prf:lemma} Monotonicity condition
:label: lem-frank-wolfe-strongly-convex-lower-bound-monotone
:enumerator: 13

On $\widetilde M$ with $s \lt 1$, the backward step does not increase the contraction factor,
$X + Y \le s$, if and only if $(1 - s)(2s + 1) \le (1 + s) r (2s + r)$.
```

Here $s - X \ge 0$, and
$(s - X)^2 - Y^2 = (1 - s)\left((1 + s) r (2s + r) - (1 - s)(2s + 1)\right)$.

## The stable trajectory

Numerically, the slow trajectory lies just above the line $s = 1 - \frac43 r$. The proof keeps the
backward iterates on curves $s = 1 - \frac43 r + c r^2$ with $c \in [1, 5/2]$.

```{prf:lemma} Bounds on the backward step
:label: lem-frank-wolfe-strongly-convex-lower-bound-xy
:enumerator: 14

For $0 \lt r \le 1/10$ and $s = 1 - \frac43 r + c r^2$ with $1 \le c \le 5/2$, the point $(r, s)$
lies in $\widetilde M$, and with $L = 1 - \frac43 r + \left(\frac{11}{9} - \frac c2\right) r^2$,

$$
L - 5r^3 \le X + Y \le L + 2r^3 .
$$
```

The expansion $X = 1 - \frac83 r + \left(2c - \frac89\right) r^2 + O(r^3)$ has a remainder in
$[0, 2r^3]$. For $Y$, expand $Y^2 = P^2 + r^4 Q$ with
$P = \frac43 r + \left(\frac{19}{9} - \frac52 c\right) r^2$ and a polynomial $Q$ whose coefficients
are bounded on $c \in [1, 5/2]$. Then $-8.4 \le Q \lt 0$, hence $P - 5r^3 \le Y \le P$.

```{prf:lemma} The stable trajectory is invariant
:label: lem-frank-wolfe-strongly-convex-lower-bound-stable
:enumerator: 15

For $0 \lt r \le 1/10$ and $s = 1 - \frac43 r + c r^2$ with $1 \le c \le 5/2$, the backward step
$(r', s') = G(r, s)$ satisfies $s' = 1 - \frac43 r' + c' r'^2$ for some $c' \in [1, 5/2]$.
```

With $Z = X + Y$ and $r' = r/Z$, the coefficient is $c' = (Z^2(Z - 1) + \frac43 r Z)/r^2$. Since
$Z \lt 1$, the bounds of Lemma 14 reduce $1 \le c' \le 5/2$ to two polynomial inequalities in $r$
and $c$. After dividing by $r^2$, they read $(c - 1)(\frac12 - 2r) + \frac{88}{27} r + O(r^2) \ge 0$
and $(\frac52 - c)(\frac12 - 2r) + \frac34 - \frac{196}{27} r + O(r^2) \ge 0$, and bounds on the
coefficients of the higher powers of $r$ over $c \in [1, 5/2]$ finish them.

## The lower bound

```{prf:theorem} Lower bound
:label: thm-frank-wolfe-strongly-convex-lower-bound-lower
:enumerator: 6

In a space with orthonormal $p, q$, for every horizon $T$ there is a starting point $x_0$ in the
ball with $r_0 = \|x_0 - p\| \ge 1/18$ such that every run with exact line search from $x_0$ has,
for all $t \le T$,

$$
r_t \ge \frac{r_0}{1 + \frac83 r_0 t}, \qquad
f(x_t) - f(p) = r_t^2 \ge \frac{9}{(54 + 8t)^2} .
$$
```

Start the backward dynamics at $(\varepsilon, 1 - \frac43 \varepsilon + 2\varepsilon^2)$ with
$\varepsilon = 1/(11 + 3T)$. By Lemma 15 the iterates $(u_k, v_k)$ stay on the stable trajectory
while $u_k \le 1/10$. There $v_{k+1} \ge 1 - \frac43 u_{k+1}$, so $1/u_k \le 1/u_{k+1} + \frac83$.
The residuals grow by at least $\varepsilon^2$ per step, so some residual exceeds $1/10$. Let $u_N$
be the first. The telescoped bound $1/u_k \ge 11 + 3(T - k)$ shows $T \lt N$. The last iterate below
the threshold has $u_{N-1} = u_N v_N \ge \frac{1}{10} \cdot \frac59 = \frac{1}{18}$ because
$v_N \ge (u_N - \frac23)^2 + \frac59$. Lemma 9 realizes $(u_{N-1}, v_{N-1})$ by a starting point.
Along every run from it, Proposition 4 and Lemma 12 show that the residuals and contraction factors
retrace the backward iterates, $r_t = u_{N-1-t}$, and telescoping gives the bound.

```{prf:theorem} Lower bound, general constants
:label: thm-frank-wolfe-strongly-convex-lower-bound-lower-scaled
:enumerator: 6

For $\mu \gt 0$ and $D \gt 0$, on the ball of diameter $D$ with the $\mu$-strongly convex objective
$f(x) = \frac\mu2 \|x - \frac D2 p\|^2$, whose minimum $0$ is attained at $\frac D2 p$, for every
horizon $T$ there is a starting point such that every run with exact line search has
$f(x_t) \ge \frac{\mu D^2}{8} \cdot \frac{9}{(54 + 8t)^2}$ for all $t \le T$.
```

Dividing by $R = D/2$ maps runs on the ball of radius $R$ to runs of the model problem, and
$f(x) = \frac{\mu R^2}{2} \|x/R - p\|^2$. So every run needs $\Omega(\sqrt{\mu D^2/\varepsilon})$
iterations to reach accuracy $\varepsilon$, and the uniform rate $O(1/\sqrt\varepsilon)$ of
Proposition 3 is tight.

```{prf:corollary} Monotone contraction factors
:label: cor-frank-wolfe-strongly-convex-lower-bound-monotone
:enumerator: 16

For every horizon $T$ there is $(r_0, s_0) \in M$ whose forward orbit $(r_t, s_t) = F^t(r_0, s_0)$
has $s_t \le s_{t+1}$ for all $t \lt T$.
```

Along the orbit of Theorem 6, Lemma 13 applies on the stable trajectory, where

$$
\begin{aligned}
&(1 + s) r (2s + r) - (1 - s)(2s + 1) \\
&\quad = r^2\left(3c - \frac{22}{9} + \left(\frac{20}{9} + \frac{2c}{3}\right) r
+ \left(2c^2 - \frac{13c}{3}\right) r^2 + 2c^2 r^3\right) \gt 0 .
\end{aligned}
$$

```{prf:corollary} Ellipsoids
:label: cor-frank-wolfe-strongly-convex-lower-bound-ellipsoid
:enumerator: 17

Let $\Phi$ be a continuous linear equivalence from a normed space onto an inner product space with
orthonormal $p, q$. On the ellipsoid $\{x : \|\Phi x\| \le 1\}$ with the quadratic
$f(x) = \|\Phi x - p\|^2$, whose minimum $0$ is attained at $\Phi^{-1} p$, for every horizon $T$
there is a starting point such that every run with exact line search has $f(x_t) \ge 9/(54 + 8t)^2$
for all $t \le T$.
```

Frank–Wolfe with exact line search is invariant under linear changes of variables. If
$(x_t, v_t, \gamma_t)$ is a run for $g \circ \Phi$ over $\Phi^{-1}(C)$, then
$(\Phi x_t, \Phi v_t, \gamma_t)$ is a run for $g$ over $C$. The gradients transform by the chain
rule, the oracle by the substitution $z = \Phi^{-1} y$, and the line search does not change. In
finite dimension, $\Phi = A^{1/2}$ gives the ellipsoids $\{x : x^\top A x \le 1\}$ of the paper.

## The construction in the plane

The widget runs Frank–Wolfe with exact line search on the unit disk with $p = (0, 1)$. For the
horizon $T$ it builds the starting point of Theorem 6 as in the proof: backward from
$(\varepsilon, 1 - \frac43 \varepsilon + 2\varepsilon^2)$ with $\varepsilon = 1/(11 + 3T)$ until the
residual exceeds $1/10$. The chart shows $t^2 h_t$ for the primal gap $h_t = r_t^2$ on log–log axes,
so a level curve is the rate $1/t^2$ and a falling curve is faster. Proposition 3 gives
$t^2 h_t \le 1$ from every starting point, and Theorem 6 gives $t^2 h_t \ge 9t^2/(54 + 8t)^2$ for
$t \le T$ from the constructed one, a bound that tends to $9/64$. The gray curve is the slow
trajectory of the construction. The red curve is the same run computed forward from the starting
point in the chosen arithmetic, and the green curve starts from a point $x_0$ of your choice: click
or drag in the left panel. The dashed segments there point to the oracle's answers.

```{anywidget} ./widgets/lb.mjs
:css: ./widgets/lb.css
{"horizon": 200, "bits": 256, "chart": "gap", "zoom": "near", "ux": 0.55, "uy": -0.35}
```

Things to try:

- **64-bit floats.** The computed run leaves the slow trajectory after about 40 steps and then
  converges much faster, so floating point does not see the lower bound beyond a few dozen
  iterations. With $b$ bits the run stays slow for about $b$ steps: the starting point of Theorem 6
  depends on $T$ and has to be known to about $T$ bits.
- **The stable band.** The second chart shows the coefficient $c_t$ in
  $s_t = 1 - \frac43 r_t + c_t r_t^2$. Along the exact trajectory it stays in $[1, 5/2]$, which is
  Lemma 15. By Lemma 14, a backward step maps $c$ to $3 - c/2$ up to terms of order $r$, so it
  halves a deviation from the slow trajectory. A forward step doubles it: the computed run leaves
  the band once its rounding error has grown to order one, and a jump follows.
- **Your own starting point.** From a typical point the run alternates between plateaus and jumps
  and falls far below the lower bound. Proposition 5 describes the jumps: a fast step needs a
  slow one before it.
- **Larger horizons.** The constructed trajectory has $K \ge T$ slow steps. The starting points for
  different horizons are close to each other, with $r_0$ between $0.09$ and $0.1$, but they differ:
  the theorem provides a starting point for each horizon. For $T = 500$ take $1024$ bits.

:::{admonition} Errata
:class: warning

Lemma 8 claims that $F$ maps $M$ to $M$, and its proof states $r_+ = rs \gt 0$. For $s = 0$, where
the iterate has reached $p$, $F(r, 0) = (0, 1/\sqrt 2)$ is not in $M$. The statement holds for the
points with $s \gt 0$, which is what is formalized; the lower bound only uses such points.
:::

:::{admonition} Stronger than the paper
:class: tip

- **Theorem 6.** The lower bound has explicit constants, $f(x_t) - f(p) \ge 9/(54 + 8t)^2$ for
  all $t \le T$, and holds for every run with exact line search from the constructed starting
  point ([](#thm-frank-wolfe-strongly-convex-lower-bound-lower)); the paper states it with
  $\Omega$.
- **Corollary 17.** The bound holds for every ellipsoid, with the quadratic adapted to it and
  with the same constants ([](#cor-frank-wolfe-strongly-convex-lower-bound-ellipsoid)); the
  paper states the existence of an ellipsoid and a quadratic.
:::

:::{note}
**Differences from the paper.**

- The setting is a real inner product space; Lemma 9 needs an orthonormal pair $p, q$, that is,
  dimension at least two. Runs are the Frank–Wolfe runs with exact line search of the core, with
  any oracle answers; the oracle of the ball is unique away from $p$.
- Lemma 1 is stated for runs with any step sizes until $p$ is reached, where the paper stops the
  algorithm.
- Proposition 3 is stated as $r_{t+1} \le r_t/(1 + r_t)$ together with the bound
  $r_t \le r_0/(1 + t r_0)$, which also holds once the run has reached $p$; Proposition 4 is stated
  as $F(r_t, s_t) = (r_{t+1}, s_{t+1})$.
- Lemma 9 is stated for every run from the reconstructed point.
- Lemma 12 is stated as $G(\widetilde M) \subseteq M$ together with $F \circ G = \mathrm{id}$ on
  $\widetilde M$; Lemma 14 and Lemma 15 are stated for $0 \lt r \le 1/10$.
- In the proof of Lemma 14, the coefficient of $r^3$ in $Q$ is enclosed in $[-1, 52]$; at $c = 1$ it
  equals $-40/27$. With the enclosure $[-2, 52]$ the bound $Q \gt -8.4$ still follows. The formal
  proof uses its own coefficient bounds.
- Theorem 6 is stated with explicit constants, $r_0 \ge 1/18$ and $f(x_t) - f(p) \ge 9/(54 + 8t)^2$,
  for every run with exact line search from the constructed point, and for $0 \le t \le T$. The
  proof takes $\varepsilon = 1/(11 + 3T)$ instead of $1/(10 + \frac83 T)$: the latter only gives
  $u_T \le 1/10$, while the last index below the threshold is defined by $u \lt 1/10$, so the
  boundary case $u_T = 1/10$ is left open.
- Corollary 17 holds for every ellipsoid, given by any continuous linear equivalence $\Phi$, with
  the quadratic $\|\Phi x - p\|^2$; the paper states the existence of one ellipsoid and one
  quadratic.
:::

## Coverage

This entry covers all numbered results of the paper: Lemma 1, Propositions 2–5, Theorem 6,
Definitions 7 and 10, Lemmas 8, 9 and 11–15, and Corollaries 16 and 17, together with the closed
form of one exact step. Not covered are the monotonicity threshold $g(r)$, which is only described
informally, the grid and bisection searches, and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWStrongConvexLB/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-strongly-convex-lower-bound.md
```
