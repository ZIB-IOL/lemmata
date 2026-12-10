---
title: The optimal T⁻⁴ rate for linear-oracle optimization over strongly convex sets
numbering:
  headings: false
---

```{include} ../_generated/provenance/linear-oracle-strongly-convex-sets.md
```

:::{note}
This entry formalizes the results of the manuscript *The Optimal $T^{-4}$ Rate for Linear-Oracle
Optimization over Strongly Convex Sets* by Sebastian Pokutta: Lemmas 2.2 and 2.3, Theorems 3.1, 3.2
and 3.4, Corollaries 3.3 and 3.5, Propositions 4.1–4.3, Lemmas 5.1–5.4, Theorem 6.1, Lemma A.1,
Propositions C.1 and G.1, and Corollary H.11; the numbers are those of the manuscript. The manuscript
contains the full proofs and is being submitted to arXiv; its arXiv identifier will be added here
once it is available. [Coverage](#sec-linear-oracle-strongly-convex-sets-coverage) lists what is
not formalized.
:::

Minimize an $L$-smooth and $\mu$-strongly convex function $f$ over a compact $\alpha$-strongly
convex set $S$ of diameter $D$, with access to $S$ only through a linear minimization oracle. On
such sets Frank–Wolfe with short steps has error $O(T^{-2})$ after $T$ iterations
[@garber2015faster], and this cannot be improved for Frank–Wolfe with short steps or exact line
search, even on a Euclidean ball
([Lower bounds for Frank–Wolfe on strongly convex sets](../frank-wolfe-strongly-convex-lower-bound/index.md),
@halbey2026lower). For methods that may query arbitrary directions, @grimmer2026lower and
@pokutta2026lower prove lower bounds of order $LD_T^2/T^2$
([Distributional lower bounds for randomized linear-oracle optimization](../distributional-linear-oracle-lower-bounds/index.md)),
where the diameter $D_T=\Theta(1/(\alpha T))$ of the hard set shrinks with the horizon. Substituting
it gives order $L/(\alpha^2T^4)$, but no rate as $T\to\infty$ for fixed $\alpha$ and $D$.

For $L$, $\mu$, $\alpha$ and $D$ fixed independently of $T$, with $0<\alpha D<2$, the optimal
rate is $T^{-4}$:

| Result | Statement |
| --- | --- |
| [](#thm-linear-oracle-strongly-convex-sets-upper) | A deterministic algorithm with error $O(T^{-4})$ after $T$ oracle calls, of which $O(\kappa\log T)$ are gradients. |
| [](#thm-linear-oracle-strongly-convex-sets-lower) | Every randomized method has expected error $\Omega(T^{-4})$ on one distribution of instances for each $T$. |
| [](#cor-linear-oracle-strongly-convex-sets-complexity) | The horizon-dependent complexity is $\Theta_{\kappa,\alpha D}(L/(\alpha^2T^4))$. |
| [](#prop-linear-oracle-strongly-convex-sets-horizon) | One distribution, fixed before $T$, gives the lower bound up to a factor $(\log T)^2$. |
| [](#thm-linear-oracle-strongly-convex-sets-fcfw) | Exact fully-corrective Frank–Wolfe can leave error $\Omega(T^{-2})$ after $T$ atom additions. |
| [](#thm-linear-oracle-strongly-convex-sets-uc-upper), [](#thm-linear-oracle-strongly-convex-sets-uc-lower), [](#cor-linear-oracle-strongly-convex-sets-uc-complexity) | On $(\alpha,q)$-uniformly convex sets the optimal rate is $T^{-(q+2)/(q-1)}$. |

Here $\kappa=L/\mu$. At the endpoint $\alpha D=2$ the set is a ball, projections are explicit after
two linear minimizations, and the rate is linear.

## Setting

Sets, objectives and oracles are those of [Frank–Wolfe: the core](../frank-wolfe-core/index.md), in
a real Hilbert space with norm $\|\cdot\|$ and inner product $\langle\cdot,\cdot\rangle$.

```{prf:definition} Strongly convex sets
:label: def-linear-oracle-strongly-convex-sets-set
:enumerator: 2.1

For $\alpha\ge0$, a set $S$ is *$\alpha$-strongly convex* if for all $x,z\in S$ and
$\theta\in[0,1]$,

$$
B\bigl((1-\theta)x+\theta z,\,\tfrac\alpha2\theta(1-\theta)\|x-z\|^2\bigr)\subseteq S,
$$

where $B(c,r)$ is the closed ball with center $c$ and radius $r$. Equivalently, $S$ is convex and
$(\alpha/2,2)$-uniformly convex ([](#def-frank-wolfe-core-uc)).
```

```{prf:lemma} The two formulations
:label: lem-linear-oracle-strongly-convex-sets-balls
:nonumber:

For $\alpha\ge0$, a set is convex and $(\alpha/2,2)$-uniformly convex if and only if it contains
the balls of [](#def-linear-oracle-strongly-convex-sets-set).
```

This is [](#lem-frank-wolfe-core-uc-strongly-convex) with $\alpha/2$ in place of $\alpha$; a set
that contains these balls contains their centers and is therefore convex.

```{prf:definition} Objectives
:label: def-linear-oracle-strongly-convex-sets-objective
:nonumber:

For $0<\mu\le L$, an *objective* with constants $L$ and $\mu$ is a differentiable function $f$
whose gradient is $L$-Lipschitz and that is $\mu$-strongly convex. The condition number is
$\kappa=L/\mu$, and $f^\star$ is the minimum of $f$ over $S$.
```

An *oracle call* chooses a point $x$ and a direction $p$ and returns
$\bigl(f(x),\nabla f(x),\operatorname{LMO}_S(p)\bigr)$, where $\operatorname{LMO}_S$ is a linear
minimization oracle of $S$ ([](#def-frank-wolfe-core-lmo)). The points it returns are called
*atoms*. A method that queries gradients and linear minimizations separately uses one call for each
and ignores the unused part of the answer, so counts in the two conventions differ by at most a
factor of two. For $p\ne0$, a *support point* of $S$ in direction $p$ is a maximizer of
$\langle p,\cdot\rangle$ over $S$, that is, a linear minimizer in direction $-p$.

```{prf:lemma} Support points
:label: lem-linear-oracle-strongly-convex-sets-support
:enumerator: 2.2

Let $S$ be $\alpha$-strongly convex with $\alpha>0$. If $x\in S$ is a support point in the
direction of a unit vector $\nu$, then for all $z\in S$,

$$
\begin{gathered}
\langle\nu,x-z\rangle\ \ge\ \tfrac\alpha2\|x-z\|^2,\\
S\subseteq B(x-\nu/\alpha,\,1/\alpha).
\end{gathered}
$$

If $S$ is compact and nonempty, there is a unique support point $v(p)$ in every direction $p\ne0$,
and support points $x$, $z$ in directions $p,q\ne0$ satisfy

$$
\|x-z\|\ \le\ \frac1\alpha\Bigl\|\frac p{\|p\|}-\frac q{\|q\|}\Bigr\| .
$$

The support function $\sigma_S(q)=\langle q,v(q)\rangle$ is differentiable at every $p\ne0$ with
gradient $v(p)$, and on every halfspace $\{p:\langle p,u\rangle\ge h\}$ with $\|u\|=1$ and $h>0$
this gradient is $1/(\alpha h)$-Lipschitz.
```

```{prf:lemma} A ball from two linear minimizations
:label: lem-linear-oracle-strongly-convex-sets-inball
:enumerator: 2.3

Let $S$ be compact and $\alpha$-strongly convex with diameter $D>0$. For any $g\ne0$ let
$s_\pm=\operatorname{LMO}_S(\pm g)$, $c=(s_++s_-)/2$ and $r=\alpha\|s_+-s_-\|^2/8$. Then

$$
\begin{gathered}
B(c,r)\subseteq S,\\
\frac{\alpha^3D^4}{128}\ \le\ r\ \le\ \frac D2 .
\end{gathered}
$$
```

```{prf:lemma} Intersections and averages
:label: lem-linear-oracle-strongly-convex-sets-averages
:enumerator: A.1

Intersections of $1$-strongly convex sets, weighted Minkowski averages $\eta A+(1-\eta)B$ with
$\eta\in[0,1]$ of two such sets, and closed unit balls are $1$-strongly convex.
```

## The upper bound

At $x_k$ the algorithm takes the *unprojected point* $y=x_k-\nabla f(x_k)/L$ and replaces the
projection of $y$ onto $S$ by a feasible point whose *projection objective*
$q_y(z)=\frac12\|z-y\|^2$ is within $\varepsilon_k^2/2$ of its minimum over $S$. The projection is
computed in the dual. With $G_y(p)=\frac12\|p\|^2-\langle y,p\rangle+\sigma_S(p)$,

$$
\min_{z\in S}q_y(z)=-\min_{p}G_y(p),
$$

and one linear minimization gives the gradient $\nabla G_y(p)=p+\operatorname{LMO}_S(-p)-y$. By
[](#lem-linear-oracle-strongly-convex-sets-support), $G_y$ is $1$-strongly convex, and on a
halfspace $Q_h=\{p:\langle p,u\rangle\ge h\}$ with $u=(y-c)/\|y-c\|$ it is
$(1+1/(\alpha h))$-smooth. Accelerated projected gradient steps on $Q_h$, at the heights
$h=D,D/2,D/4,\dots$, need $O(\sqrt{1+1/(\alpha h)})$ linear minimizations each. A feasible point is
recovered from the weighted average $\bar s$ of the atoms as the point of the segment $[c,\bar s]$
closest to $y$, where $B(c,r)\subseteq S$ is the ball of
[](#lem-linear-oracle-strongly-convex-sets-inball).

```{figure} ./images/step-geometry.svg
:name: fig-linear-oracle-strongly-convex-sets-step
:alt: Three panels. First, "Take a gradient step": the set S as an ellipse, a point x_k inside it and an arrow labelled minus g_k over L to a point y outside the set. Second, "Solve in dual space": an axis u with marks h/2 and h, the shaded halfspace Q_h to the right of h and a dual point p_i in it; one LMO per dual step. Third, "Recover x' in S": the ellipse with center c, two atoms on its boundary and their average, and the point x' of the segment from c to the average that is closest to y.
:width: 100%

One approximate projection, with $g_k=\nabla f(x_k)$. The outer panels show the same set $S$ and the
unprojected point $y$; the middle panel is in dual coordinates along $u$, and lowering the height
$h$ enlarges the shaded halfspace $Q_h$. In the last panel the atoms are averaged to $\bar s$, and
the returned point $x'$ is the point of the segment $[c,\bar s]$ closest to $y$.
```

**Algorithm 1** (projected gradient with approximate projections). From a feasible starting point
$x_{\rm in}$ and for an accuracy $\varepsilon>0$:

1. With $g=\nabla f(x_{\rm in})$, compute $s_\pm=\operatorname{LMO}_S(\pm g)$,
   $c=(s_++s_-)/2$ and $r=\alpha\|s_+-s_-\|^2/8$.
2. With $g=\nabla f(c)$ and $s=\operatorname{LMO}_S(g)$, let $x_0$ be the point of $[c,s]$ closest
   to $c-g/L$.
3. Put $\tau=1-1/(2\kappa)$. While $LD^2\tau^k/2>\varepsilon$: with $g=\nabla f(x_k)$,
   $y=x_k-g/L$, $\varepsilon_k=D\tau^{k/2}/\sqrt{2\kappa}$ and $s=\operatorname{LMO}_S(g)$, let
   $\tilde x_k$ be the point of $[x_k,s]$ closest to $y$, let $x'$ be the output of Algorithm 2
   for $(y,\varepsilon_k,\tilde x_k,c,r)$, and let $x_{k+1}$ be the point of $[\tilde x_k,x']$
   closest to $y$.

A zero gradient ends the run with the current point.

**Algorithm 2** (approximate projection of $y$). Given a tolerance $0<\varepsilon\le D$, a point
$\tilde x\in S$ and a ball $B(c,r)\subseteq S$: if $y=c$ return $c$. Otherwise put
$u=(y-c)/\|y-c\|$ and let $p_0$ be the projection of $y-\tilde x$ onto $Q_D$. For
$h=D,D/2,D/4,\dots$ run one *stage*: with $B=1+1/(\alpha h)$, $N=\lceil16\sqrt B\rceil$,
$w_0=z_0=p_0$ and $\bar s_0=c$, for $i=1,\dots,N$ let $\gamma_i=2/(i+1)$, $A_i=i(i+1)/(4B)$,

$$
\begin{aligned}
p_i&=(1-\gamma_i)w_{i-1}+\gamma_iz_{i-1},\\
s_i&=\operatorname{LMO}_S(-p_i),\\
\bar s_i&=(1-\gamma_i)\bar s_{i-1}+\gamma_is_i,\\
w_i&=\operatorname{proj}_{Q_h}\bigl((1-1/B)p_i+(y-s_i)/B\bigr),\\
z_i&=\operatorname{proj}_{Q_h}\Bigl(\frac{p_0+A_i(y-\bar s_i)}{1+A_i}\Bigr).
\end{aligned}
$$

If $h\le r^2\varepsilon/(D(D+2r))$, return the point of $[c,\bar s_N]$ closest to $y$; otherwise
continue at the next height from $p_0=w_N$.

```{prf:proposition} Projection accuracy and LMO cost
:label: prop-linear-oracle-strongly-convex-sets-model
:enumerator: 4.1

Let $S$ be compact and $\alpha$-strongly convex with diameter $D$, let $B(c,r)\subseteq S$ with
$r>0$, and let $0<\varepsilon\le D$. For every $y$ and every $\tilde x\in S$, Algorithm 2 returns
$x'\in S$ with

$$
q_y(x')-\min_{z\in S}q_y(z)\ \le\ \varepsilon^2/2
$$

using at most $256\,(1+D/r)/\sqrt{\alpha\varepsilon}$ linear minimizations.
```

```{prf:proposition} Inexact projected gradient
:label: prop-linear-oracle-strongly-convex-sets-inexact
:enumerator: 4.2

Let $S$ be convex and $f$ an objective with constants $0<\mu\le L$. Let $x_k\in S$ and
$y_k=x_k-\nabla f(x_k)/L$, and suppose $q_{y_k}(x_{k+1})\le q_{y_k}(v)+\delta_k$ for all $v\in S$
and all $k$. Then, with $\rho=1-\mu/L$, for every $v\in S$ and every $K\ge0$,

$$
\begin{aligned}
f(x_K)-f(v)\ \le\ {}&\rho^K\bigl(f(x_0)-f(v)\bigr)\\
&+L\sum_{j=0}^{K-1}\rho^{K-1-j}\delta_j .
\end{aligned}
$$
```

This bound is folklore; the proposition assumes the accuracies $\delta_k$ and makes no statement
about the cost of achieving them.

```{prf:theorem} Upper bound
:label: thm-linear-oracle-strongly-convex-sets-upper
:enumerator: 3.1

Let $f$ be an objective with constants $0<\mu\le L$ and let $S$ be compact and $\alpha$-strongly
convex with diameter $D>0$. For every feasible starting point and every $\varepsilon>0$,
Algorithm 1 returns a point $x\in S$ with $f(x)-f^\star\le\varepsilon$ after at most

$$
5+2080\Bigl(1+\frac{128}{(\alpha D)^3}\Bigr)\kappa^{5/4}\Bigl(\frac{L}{\alpha^2\varepsilon}\Bigr)^{1/4}
$$

gradient evaluations and linear minimizations, of which at most
$3+2\kappa\log(2+LD^2/\varepsilon)$ are gradient evaluations.
```

```{prf:proof} of [](#thm-linear-oracle-strongly-convex-sets-upper)
:nonumber:

*Sketch.* The segment step from $c$ gives $f(x_0)-f^\star\le LD^2/2$. By
[](#prop-linear-oracle-strongly-convex-sets-model) the point $x_{k+1}$ minimizes $q_y$ over $S$ up
to $\varepsilon_k^2/2$, so the one-step form of [](#prop-linear-oracle-strongly-convex-sets-inexact)
gives $f(x_{k+1})-f^\star\le(1-1/\kappa)(f(x_k)-f^\star)+LD^2\tau^k/(4\kappa)$, and by induction
$f(x_k)-f^\star\le LD^2\tau^k/2$. Iteration $k$ costs one gradient, one atom and at most
$256(1+D/r)/\sqrt{\alpha\varepsilon_k}$ further atoms. These costs grow geometrically with ratio
$\tau^{-1/4}$, so their sum is governed by the last term; with $1-\tau^{1/4}\ge1/(8\kappa)$ and
$D/r\le128/(\alpha D)^3$ from [](#lem-linear-oracle-strongly-convex-sets-inball) this is the
stated bound.
```

The fourth power comes from the cost $O(\varepsilon^{-1/2})$ of a projection with error
$\varepsilon^2/2$: an error $\delta$ in the projection objective costs $O(\delta^{-1/4})$ linear
minimizations, and the outer iterations decrease $\delta$ geometrically.

The restarted accelerated outer loop of conditional gradient sliding [@lan2016conditional], with
these approximate projections as subproblems, improves the dependence on $\kappa$. Its projections
are computed as *primal–dual pairs* $(z,\hat p)$ with $z\in S$ and
$q_y(z)+G_y(\hat p)\le\delta$; since $-G_y(\hat p)\le\min_Sq_y$, the gap $\delta$ bounds the
projection error of $z$.

**Algorithm 3** (accelerated outer loop). After a setup as in Algorithm 1, put
$N=\lceil4\sqrt\kappa\rceil$. In phase $s$, while $\Delta_s=2^{-s}LD^2/2>\varepsilon$, start from
$y_0=v_0=p_s$ and for $k=1,\dots,N$ let $\gamma_k=2/(k+1)$, $\beta_k=2L/k$,
$z_k=(1-\gamma_k)y_{k-1}+\gamma_kv_{k-1}$ and $t_k=v_{k-1}-\nabla f(z_k)/\beta_k$; compute a
primal–dual pair $(x_k,\hat p_k)$ for $t_k$ with gap at most
$\min\{D^2/2,(N+1)\Delta_s/(16L)\}$, and set $v_k=t_k-\hat p_k$ and
$y_k=(1-\gamma_k)y_{k-1}+\gamma_kx_k$. The phase returns $p_{s+1}=y_N$.

```{prf:proposition} Accelerated outer loop
:label: prop-linear-oracle-strongly-convex-sets-accelerated
:enumerator: 4.3

Under the hypotheses of [](#thm-linear-oracle-strongly-convex-sets-upper), Algorithm 3 returns
$x\in S$ with $f(x)-f^\star\le\varepsilon$ after at most
$1+\lceil4\sqrt\kappa\rceil\max\{0,\lceil\log_2\frac{LD^2}{2\varepsilon}\rceil\}$ gradient
evaluations, and the total number of gradient evaluations and linear minimizations is at most

$$
\begin{gathered}
3+\Bigl(1+\frac{128}{(\alpha D)^3}\Bigr)\bigl(a_\varepsilon+b_\varepsilon\bigr),\\
a_\varepsilon=4500\sqrt{\frac{\kappa}{\alpha D}}\,\log\Bigl(2+\frac{LD^2}{\varepsilon}\Bigr),\\
b_\varepsilon=9100\,\kappa^{3/8}\Bigl(\frac{L}{\alpha^2\varepsilon}\Bigr)^{1/4}.
\end{gathered}
$$
```

```{figure} ./images/accelerated.svg
:name: fig-linear-oracle-strongly-convex-sets-accelerated
:alt: Two log-log plots against the condition number kappa from 1 to 1024, for accuracy 10^-6. Left, gradients: the projected gradient outer loop grows like kappa, the accelerated outer loop like the square root of kappa. Right, linear minimizations: the projected gradient outer loop grows like kappa to the 5/4, the accelerated one like kappa to the 3/8. Solid lines are calls until termination, dashed lines calls until the first sufficiently accurate iterate.
:width: 100%

Oracle calls versus $\kappa$ for the two outer loops (log scales), on a fixed $20$-dimensional
ellipsoid with semi-axes from $0.6$ to $1$ and quadratics with spectrum $[1/\kappa,1]$ whose
unconstrained minimizer lies on the boundary. Solid: calls until termination, which guarantees
error at most $\varepsilon=10^{-6}$. Dashed: calls until the first $\varepsilon$-accurate iterate.
Dotted lines are slope references, not fits. A numerical illustration, not part of the
formalization.
```

The projections of Algorithm 3 are computed by a variant of Algorithm 2 that needs no radius. For a
feasible candidate $z$ and a dual point $p$ with atom $v(p)=\operatorname{LMO}_S(-p)$, the
*duality gap*

$$
\begin{gathered}
C_y(z,p)=\min\bigl\{q_y(z),\ g_y(z,p)\bigr\},\\
g_y(z,p)=\tfrac12\|z-y+p\|^2+\langle v(p)-z,p\rangle,
\end{gathered}
$$

can be computed from $z$, $p$ and $v(p)$ alone and bounds the projection error of $z$, since
$g_y(z,p)=q_y(z)+G_y(p)$. The variant
evaluates the gap before every stage and returns the candidate once it is at most
$\varepsilon^2/2$.

```{prf:proposition} Stopping by the duality gap
:label: prop-linear-oracle-strongly-convex-sets-gap
:enumerator: G.1

Let $S$ be compact and $\alpha$-strongly convex with diameter $D$. The variant of Algorithm 2 that
stops by the duality gap returns, for $0<\varepsilon\le D$, a feasible point with projection error
at most $\varepsilon^2/2$ after at most $1+256(1+D/r)/\sqrt{\alpha\varepsilon}$ linear
minimizations, for every ball $B(c,r)\subseteq S$ around its center $c$; the radius is not an
input. Algorithm 1 with this routine and a segment step from $x_{\rm in}$ as first iterate returns
a feasible $\varepsilon$-accurate point after at most
$3+2080(1+128/(\alpha D)^3)\kappa^{5/4}(L/(\alpha^2\varepsilon))^{1/4}$ oracle calls, of which at
most $2+2\kappa\log(2+LD^2/\varepsilon)$ are gradient evaluations.
```

## The lower bound

The lower bound enlarges the permuted family of @grimmer2026lower by two coordinates, which set the
diameter without revealing the hidden optimizer, and then uses the estimation bound of
@pokutta2026lower. Fix $T\ge0$ and $d=64(T+1)$, and for a permutation $\pi$ of $\{1,\dots,d\}$ let

$$
\begin{gathered}
C=(d^2+d+2)^{-1/2},\qquad w_j=C\sqrt{2j},\\
w_i^\pi=w_{\pi(i)},\\
S_\pi=\Bigl\{x\in\mathbb R^d:\tfrac12\|x\|^2+\sum_{i=1}^dw_i^\pi|x_i|\le C^2\Bigr\}.
\end{gathered}
$$

Let $\rho\in(0,1)$ be the solution of
$\sum_j[\frac12\rho^2(w_d-w_j)^2+\rho w_j(w_d-w_j)]=C^2$, and put
$u_{\pi,i}=\rho(w_d-w_i^\pi)$, $\lambda=\rho/(1-\rho)$ and $M=\lambda w_d$; then $u_\pi$ minimizes
$\frac12\|x-M\mathbf 1\|^2$ over $S_\pi$
([](#lem-distributional-linear-oracle-lower-bounds-optimum)).

```{prf:lemma} Estimation after $T$ original queries
:label: lem-linear-oracle-strongly-convex-sets-estimation
:enumerator: 5.1

Let $\Pi$ be a uniform permutation and $V\in\mathbb R^d$ an estimator computed by a randomized
procedure from at most $T$ linear minimizations over $S_\Pi$, with the oracle selection
$\operatorname{LMO}_{S_\pi}(0)=0$ and an independent seed $U$. Then

$$
\mathbb E_{\Pi,U}\|V-u_\Pi\|^2\ \ge\ \frac{C^2}{384\,d^2}\ \ge\ \frac1{768\,d^4}.
$$

The estimator may take values anywhere in $\mathbb R^d$.
```

Theorem 2.7 of @pokutta2026lower bounds the objective error of feasible outputs; this is the
estimation form of its proof. In the formal statement the expectation over the seed is taken in
$[0,\infty]$, so no integrability is assumed.

Write points of $\mathbb R^{d+2}$ as $y=(x,t,z)$. For given $0<\alpha D<2$ let

$$
\begin{gathered}
\eta=\tfrac12\min\Bigl\{1-\frac{\alpha D}2,\ \frac{\alpha D}{2\sqrt2\,C}\Bigr\},\\
\sqrt2\,C\eta\sqrt{1-b^2}+(1-\eta)b=\frac{\alpha D}2,\\
a=\sqrt{1-b^2},
\end{gathered}
$$

with a root $b\in(0,1)$ of the middle equation, and define the *hidden summand*, the *public
summand* and the feasible set by

$$
\begin{aligned}
H_\pi&=\Bigl\{y:\|y\|^2+2a\sum_iw_i^\pi|x_i|+2b|t|\\
&\qquad\qquad\le2a^2C^2\Bigr\},\\
P_a&=\bigl\{y:(\|x\|+a)^2+t^2+z^2\le1\bigr\},\\
K_\pi&=\tfrac1\alpha\bigl(\eta H_\pi+(1-\eta)P_a\bigr).
\end{aligned}
$$

With $s=\eta a/\alpha$, $t_0=(1-\eta)b/\alpha$ and $t_c=t_0+L\eta\lambda b/(\alpha\mu)$, the common
objective is

$$
\begin{aligned}
f(x,t,z)={}&\tfrac L2\|x-sM\mathbf 1\|^2\\
&+\tfrac\mu2\bigl((t-t_c)^2+z^2\bigr),
\end{aligned}
$$

and $(0,t_0,0)$ is a feasible starting point shared by all instances.

```{prf:lemma} The hard family
:label: lem-linear-oracle-strongly-convex-sets-family
:enumerator: 5.2, 5.4

Let $0<\mu\le L$ and $0<\alpha D<2$. Every set $K_\pi$ is compact and $\alpha$-strongly convex, has
diameter exactly $D$, and is not $\beta$-strongly convex for any $\beta>\alpha$. The objective $f$
is $L$-smooth and $\mu$-strongly convex, and neither constant can be improved. Its minimizer over
$K_\pi$ is $y^\star_\pi=(su_\pi,t_0,0)$, and for every $y=(x,t,z)\in K_\pi$,

$$
f(y)-f(y^\star_\pi)\ \ge\ \tfrac L2\|x-su_\pi\|^2 .
$$
```

```{prf:lemma} One query suffices
:label: lem-linear-oracle-strongly-convex-sets-simulate
:enumerator: 5.3

For the oracle selection $\operatorname{LMO}_{K_\pi}(0)=0$, the answer of a linear minimization
over $K_\pi$ in a direction $P$ is an explicit function of $P$, of data that do not depend on
$\pi$, and of the answer of one linear minimization over $S_\pi$, in the direction of the
$x$-part of $P$.
```

In the formal statement, every exact linear minimization oracle of $K_\pi$ with answer $0$ at $0$
equals this function. The multiplier of the scalar equation behind it is chosen by the
intermediate value theorem; its exact solution is not formalized, and the lower bound does not
need it.

```{prf:theorem} Distributional lower bound
:label: thm-linear-oracle-strongly-convex-sets-lower
:enumerator: 3.2

For every $T\ge0$, all $0<\mu\le L$ and all $\alpha,D>0$ with $\alpha D<2$, every randomized
method that makes at most $T$ oracle calls on the instance $(f,K_\Pi)$, with a uniform
permutation $\Pi$ fixed before the seed $U$ is drawn, satisfies

$$
\begin{gathered}
\mathbb E_{\Pi,U}\bigl[f(\hat x_T)-f^\star\bigr]\ \ge\ c_0L\,r_T,\\
r_T=\min\Bigl\{\frac{D^2}{(T+1)^2},\ \frac{(1-\alpha D/2)^3}{\alpha^2(T+1)^4}\Bigr\},\\
c_0=\frac1{3\cdot2^{35}} .
\end{gathered}
$$

Moreover, for each method some fixed permutation satisfies the same bound in expectation over the
seed alone. The sets have dimension $64(T+1)+2$.
```

```{prf:proof} of [](#thm-linear-oracle-strongly-convex-sets-lower)
:nonumber:

*Sketch.* Run the method on $K_\Pi$, answering each linear minimization by
[](#lem-linear-oracle-strongly-convex-sets-simulate) and the first-order queries from the common
quadratic. This reproduces its transcript with at most $T$ queries to the original oracle. If the
output is $(\hat x,\hat t,\hat z)$, then $\hat x/s$ is an estimator to which
[](#lem-linear-oracle-strongly-convex-sets-estimation) applies, and the loss inequality of
[](#lem-linear-oracle-strongly-convex-sets-family) gives
$\mathbb E[f-f^\star]\ge\frac{Ls^2}2\mathbb E\|\hat x/s-u_\Pi\|^2\ge Ls^2/(1536\,d^4)$. The
definition of $\eta$ gives $s^2\ge\min\{(1-\alpha D/2)^3/(4\alpha^2),\,D^2/(64C^2)\}$.
```

A method is a family of deterministic adaptive strategies indexed by a seed; its output must be
feasible for every instance and every seed and measurable in the seed, and a method that makes
fewer calls is padded. The oracle may be any exact linear minimization oracle of $K_\pi$ that
answers the direction $0$ with $0$.

```{prf:proposition} One distribution for all horizons
:label: prop-linear-oracle-strongly-convex-sets-horizon
:enumerator: C.1

Let $0<\mu\le L$ and $0<\alpha D<2$, let $\mathcal D_T$ be the distribution of
[](#thm-linear-oracle-strongly-convex-sets-lower) at horizon $T$, and put

$$
P=\sum_{j\ge0}p_j\,\mathcal D_{2^j},\qquad p_j=\frac6{\pi^2(j+1)^2}.
$$

Then $P$ is a probability distribution, every instance in its support has diameter $D$ and largest
strong convexity constant $\alpha$, and for every randomized method and every $T\ge1$ the output
after $T$ calls satisfies

$$
\mathbb E_{P,U}\bigl[f(\hat x_T)-f^\star\bigr]\ \ge\ \frac{3c_0\,L\,r_T}{8\pi^2(2+\log_2T)^2},
$$

with the rate $r_T$ of [](#thm-linear-oracle-strongly-convex-sets-lower).
```

## The oracle complexity

For a horizon $T$, the *horizon-dependent complexity* is

$$
\begin{aligned}
V_T(L,\mu,\alpha,D)=\inf_{\mathcal A}\ &\sup_{n,\,f,\,S,\,x_{\rm in}}\\
&\mathbb E_U\bigl[f(\hat x_T)-f^\star\bigr] ,
\end{aligned}
$$ (eq-linear-oracle-strongly-convex-sets-complexity)

where the infimum ranges over the randomized methods $\mathcal A$ that make at most $T$ oracle
calls, and the supremum over all dimensions $n$, all objectives $f$ with constants $L$ and $\mu$,
all compact $\alpha$-strongly convex sets $S\subseteq\mathbb R^n$ of diameter $D$ with a linear
minimization oracle, and all feasible starting points. Here $L$, $\mu$ and $\alpha$ are bounds and
$D$ is the diameter. The error takes values in $[0,\infty]$.

```{prf:corollary} Matching oracle complexity
:label: cor-linear-oracle-strongly-convex-sets-complexity
:enumerator: 3.3

For $0<\mu\le L$ and $0<\alpha D<2$,

$$
\begin{gathered}
c_{\rm lo}\,\frac L{\alpha^2(T+1)^4}\ \le\ V_T,\\
V_T\ \le\ c_{\rm up}\,\frac L{\alpha^2(T+1)^4},
\end{gathered}
$$

with $c_{\rm lo}=c_0\min\{(\alpha D)^2,(1-\alpha D/2)^3\}$ and
$c_{\rm up}=16\cdot2080^4(1+128/(\alpha D)^3)^4\kappa^5$; the lower bound holds for every $T\ge0$
and the upper bound for every $T\ge2$. With the accelerated outer loop,
$c_{\rm up}=16\cdot18200^4(1+128/(\alpha D)^3)^4\kappa^{3/2}$ for
$T\ge T_0=\lceil(72000(1+128/(\alpha D)^3)\sqrt{\kappa/(\alpha D)}+3)^2\rceil$. The minimum number
$N_\varepsilon$ of oracle calls that guarantees expected error at most $\varepsilon$ satisfies

$$
\begin{gathered}
\Bigl(\frac{c_{\rm lo}L}{\alpha^2\varepsilon}\Bigr)^{1/4}-1\ \le\ N_\varepsilon,\\
N_\varepsilon\ \le\
\max\Bigl\{2,\Bigl\lceil\Bigl(\frac{c_{\rm up}L}{\alpha^2\varepsilon}\Bigr)^{1/4}\Bigr\rceil\Bigr\},
\end{gathered}
$$

and with the accelerated constant the same holds with $T_0$ in place of $2$. All bounds remain
valid if the supremum is restricted to instances that attain the constants $L$, $\mu$, $\alpha$
exactly, and if the infimum is taken over deterministic methods only.
```

For $2\le T\le10$ the upper bound comes from two calls, one gradient at $x_{\rm in}$ and the atom in
its direction, which leave error at most $LD^2/2$. In the formal statement the four versions of
$V_T$ (randomized or deterministic methods, all instances or those attaining the constants) are
ordered, the lower bound is stated for the smallest and the upper bounds for the largest.

## Fully-corrective Frank–Wolfe

*Exact fully-corrective Frank–Wolfe* starts from an atom $x_0$ with active set $A_0=\{x_0\}$; step
$t$ adds an exact linear minimizer $s_t$ of $\langle\nabla f(x_t),\cdot\rangle$ over $S$ to the
active set, and $x_{t+1}$ minimizes $f$ exactly over the convex hull of $A_{t+1}=A_t\cup\{s_t\}$.
On polytopes this method converges linearly ([](#thm-away-step-frank-wolfe-fcfw)); the run of that
entry is stated for finitely many vertices, and this entry uses the same notion for arbitrary
compact sets.

```{prf:theorem} A slow trajectory for exact full correction
:label: thm-linear-oracle-strongly-convex-sets-fcfw
:enumerator: 6.1

For every $T\ge1$ there are a compact convex set $S\subseteq\mathbb R^{T+1}$ with nonempty
interior, diameter $32$ and largest strong convexity constant $1/128$, containing $0$, and an
exposed point $x_0\in S$, such that exact fully-corrective Frank–Wolfe runs for
$f(x)=\frac12\|x\|^2$ from $x_0$ exist and every such run satisfies

$$
f(x_k)-f^\star=\frac{2T-k}{2T^3}\qquad(0\le k\le T).
$$

In particular $T$ atom additions leave the error $1/(2T^2)$, and exact fully-corrective
Frank–Wolfe has no $O(T^{-4})$ guarantee on the class of compact $1/128$-strongly convex sets of
diameter $32$.
```

All atoms up to step $T$ have the same coordinate $1/T$ along a fixed unit vector $v$, and the
minimizer is the origin. The corrections remove the other coordinates one at a time, but every
convex combination of these atoms keeps the coordinate $1/T$ along $v$.

```{figure} ./images/ordered.svg
:name: fig-linear-oracle-strongly-convex-sets-ordered
:alt: Two log-log plots against the total number N of first-order calls and linear minimizations, from 3 to 10000. Left, objective error: Frank-Wolfe with exact line search and exact full correction decay like N to the minus 2, the accelerated projection like N to the minus 4. Right, the Frank-Wolfe gap: all three decay roughly like N to the minus 2, and the accelerated projection lies above the other two.
:width: 100%

One fixed problem in dimension $10{,}000$ with $f(x)=\frac12\|x\|^2$ and a common number $N$ of
oracle calls, counting first-order calls and linear minimizations separately. Left: objective
error. Right: the Frank–Wolfe gap computed with the objective gradient. Blue circles are the
outputs of independent runs of Algorithm 1 with prescribed accuracies. Dotted powers are guides, not
fits. A numerical illustration on a finite range, not part of the formalization.
```

## Uniformly convex sets

Both bounds extend to convex $(\alpha,q)$-uniformly convex sets with $q\ge2$
([](#def-frank-wolfe-core-uc)), which for $q=2$ are the $2\alpha$-strongly convex sets. On such sets Frank–Wolfe with short steps
has error $O(T^{-q/(q-1)})$ for strongly convex objectives
([](#thm-frank-wolfe-uniformly-convex-sets-heb-rate), @kerdreux2021projection), and this order is
attained on planar $\ell_q$-balls ([](#thm-sharp-frank-wolfe-rates-sharp-heb)). The optimal rate
for linear-oracle methods is better by the factor $T^{-2/(q-1)}$.

The support map of such a set is in general only Hölder continuous, and the dual of the projection
is smooth only up to an additive error: for $p\in Q_h$, all $t$ and every $\rho>0$,

$$
\begin{aligned}
G_y(t)\ \le\ {}&G_y(p)+\langle p+v(p)-y,t-p\rangle\\
&+\frac12\Bigl(1+\frac1{2\alpha h\rho^{q-2}}\Bigr)\|t-p\|^2\\
&+\alpha h\rho^q .
\end{aligned}
$$

Accelerated steps accumulate this error, which forces longer stages. Algorithm 1 is used with the
radius $r=\alpha\|s_+-s_-\|^q/4$ and, at height $h$, with

$$
\begin{gathered}
B_h=1+\frac1{2\alpha h\rho_h^{q-2}},\qquad N_h=\bigl\lceil32\sqrt{B_h}\bigr\rceil,\\
\rho_h=\min\Bigl\{\Bigl(\frac h{132\alpha}\Bigr)^{1/q},
\Bigl(\frac{\sqrt2\,h^{3/2}}{132\sqrt\alpha}\Bigr)^{2/(q+2)}\Bigr\}.
\end{gathered}
$$

```{prf:theorem} Uniformly convex sets, upper bound
:label: thm-linear-oracle-strongly-convex-sets-uc-upper
:enumerator: 3.4 (i)

Let $q\ge2$, let $S$ be compact, convex and $(\alpha,q)$-uniformly convex with diameter $D>0$, and
let $f$ be an objective with constants $0<\mu\le L$. For every $\varepsilon>0$, Algorithm 1 with
the radius and the stage constants above returns $x\in S$ with $f(x)-f^\star\le\varepsilon$ after
at most

$$
\begin{aligned}
7&+4\kappa\log\Bigl(2+\frac{LD^2}{\varepsilon}\Bigr)\\
&+C\kappa\Bigl(\frac{\kappa LD^2}{\varepsilon}\Bigr)^{(q-1)/(q+2)}
\end{aligned}
$$

oracle calls, of which at most $3+2\kappa\log(2+LD^2/\varepsilon)$ are gradient evaluations. The
constant $C$ is explicit and depends on $\alpha$ and $D$ only through $\alpha D^{q-1}$.
```

For the lower bound, a set with strong convexity constant $1/R$ and diameter $\Delta$ is
$(1/(2R\Delta^{q-2}),q)$-uniformly convex, so the scale of the hidden summand is limited by its
diameter relative to its curvature radius. In the family above this ratio is of order $1/d$; a
modified family reduces it to order $d^{-3/2}$. With $d=128(T+1)$ and $m=T+2$, the weights
$w_1,\dots,w_{m-1}$ are replaced by $w_m$ and normalized, and the hidden summand gets a term
$2c|z|$. The modified sets $\bar K_\pi$ depend on the positions of the replaced weights, which
$T+1$ original queries locate; after that, one original query per call suffices again.

```{prf:theorem} Uniformly convex sets, lower bound
:label: thm-linear-oracle-strongly-convex-sets-uc-lower
:enumerator: 3.4 (ii)

Let $q\ge2$, $0<\mu\le L$ and $2^q\alpha D^{q-1}\le1$, and let $T\ge0$ and $d=128(T+1)$. The sets
$\bar K_\pi\subseteq\mathbb R^{d+2}$ of the modified family are compact, convex and
$(\alpha,q)$-uniformly convex with diameter exactly $D$, and there is a common quadratic $f$ that is
$L$-smooth and $\mu$-strongly convex, such that every randomized method that makes at most $T$
oracle calls satisfies

$$
\begin{gathered}
\mathbb E_{\Pi,U}\bigl[f(\hat x_T)-f^\star\bigr]\ \ge\ \frac L{36864}\,\bar r_T,\\
\bar r_T=\min\Bigl\{\frac{D^2}{768\,d},\ \bigl(K_q\,\alpha^2d^{\,q+2}\bigr)^{-\frac1{q-1}}\Bigr\},\\
K_q=2^{2q+4}\,192^{q-2},
\end{gathered}
$$

and some fixed member of the family satisfies the same bound in expectation over the seed alone.
```

Let $V_T^{(q)}(L,\mu,\alpha,D)$ be the complexity
[](#eq-linear-oracle-strongly-convex-sets-complexity) with the supremum over the compact convex
$(\alpha,q)$-uniformly convex sets of diameter $D$.

```{prf:corollary} Oracle complexity on uniformly convex sets
:label: cor-linear-oracle-strongly-convex-sets-uc-complexity
:enumerator: 3.5

Let $q\ge2$, $p=(q+2)/(q-1)$, $0<\mu\le L$ and $2^q\alpha D^{q-1}\le1$. Then

$$
\begin{gathered}
c_{\rm lo}\,\frac L{\alpha^{2/(q-1)}(T+1)^p}\ \le\ V_T^{(q)},\\
V_T^{(q)}\ \le\ c_{\rm up}\,\frac L{\alpha^{2/(q-1)}(T+1)^p},
\end{gathered}
$$

where $c_{\rm lo}>0$ depends only on $q$ and $\beta=\alpha D^{q-1}$, and $c_{\rm up}$ only on $q$,
$\kappa$ and $\beta$; the lower bound holds for every $T\ge0$ and the upper bound for every
$T\ge2$. Explicitly,

$$
\begin{aligned}
c_{\rm lo}&=\frac1{36864}\min\Bigl\{\frac{\beta^{2/(q-1)}}{768\cdot128},\\
&\qquad\qquad 128^{-p}\bigl(2^{2q+4}\,192^{q-2}\bigr)^{-\frac1{q-1}}\Bigr\},\\
c_{\rm up}&=\beta^{2/(q-1)}(32p+2C)^p\kappa^{p+1},
\end{aligned}
$$

with the constant $C$ of [](#thm-linear-oracle-strongly-convex-sets-uc-upper). The minimum number
$N_\varepsilon$ of oracle calls for expected error at most $\varepsilon$ satisfies

$$
\begin{gathered}
\Bigl(\frac{c_{\rm lo}L}{\alpha^{2/(q-1)}\varepsilon}\Bigr)^{1/p}-1\ \le\ N_\varepsilon,\\
N_\varepsilon\ \le\
\max\Bigl\{2,\Bigl\lceil\Bigl(\frac{c_{\rm up}L}{\alpha^{2/(q-1)}\varepsilon}\Bigr)^{1/p}\Bigr\rceil\Bigr\}.
\end{gathered}
$$

Both bounds remain valid if the infimum is taken over deterministic methods only.
```

The exponent $p$ equals $4$ for $q=2$ and decreases to $1$ as $q\to\infty$. The lower bound needs
$2^q\alpha D^{q-1}\le1$, whereas $(\alpha,q)$-uniformly convex sets of diameter $D$ exist up to
$\alpha D^{q-1}=2$; for $q>2$ no lower bound is known in the remaining range. The instances of the
lower bound are shown to belong to the class, not to attain the constant $\alpha$ exactly.

```{prf:corollary} Strongly convex sets with small $\alpha D$
:label: cor-linear-oracle-strongly-convex-sets-small
:enumerator: H.11

Let $0<\mu\le L$ and $\alpha D\le1/2$. For every $T\ge0$, with $d=128(T+1)$, the complexity
[](#eq-linear-oracle-strongly-convex-sets-complexity) of the $\alpha$-strongly convex sets of
diameter $D$ satisfies

$$
V_T\ \ge\ \frac L{36864}\min\Bigl\{\frac{D^2}{768\,d},\ \frac1{64\,\alpha^2d^4}\Bigr\}.
$$
```

This is the case $q=2$ of [](#thm-linear-oracle-strongly-convex-sets-uc-lower) with $\alpha/2$ as
uniform convexity constant. It improves the first term $D^2/(T+1)^2$ of
[](#thm-linear-oracle-strongly-convex-sets-lower) to order $D^2/(T+1)$: for
$\alpha D\le(T+1)^{-3/2}$ every method has error at least of order $LD^2/(T+1)$ after $T$ calls.

(sec-linear-oracle-strongly-convex-sets-coverage)=
## Coverage

The entry covers every numbered result of the manuscript except three, which have paper proofs
only: Proposition A.2 (for $\alpha D=2$ the set is a ball determined by two linear minimizations,
and the rate is linear), Proposition D.1 (the atoms of Algorithm 2 are Frank–Wolfe atoms of the
projection objective) and Proposition G.2 (backtracking without an estimate of $L$). Results quoted
from other work, the numerical experiments behind the two plots, and the Julia implementation are
not part of the formalization.

Three points of the formal statements differ from the wording above.

- The algorithms are functions on exact real data which return their output together with their
  numbers of linear minimizations and gradient evaluations. For the complexity
  [](#eq-linear-oracle-strongly-convex-sets-complexity) they are also written as adaptive query
  trees whose number of oracle calls equals these counters; the duality-gap loops of Algorithm 3 are
  cut at $T+1$ probes there, which never happens on a run with at most $T$ calls.
- The proofs use first-order formulations of the hypotheses: a gradient map with a Lipschitz bound,
  the inequality $f(x)+\langle\nabla f(x),z-x\rangle+\frac\mu2\|z-x\|^2\le f(z)$, the balls of
  [](#def-linear-oracle-strongly-convex-sets-set), and oracles that return support points. They are
  equivalent to the notions of the core used in the statements, and the equivalences are part of the
  formalization.
- The lemmas of Appendix H of the manuscript behind
  [](#thm-linear-oracle-strongly-convex-sets-uc-upper) and
  [](#thm-linear-oracle-strongly-convex-sets-uc-lower), and the lemmas of Appendix D behind
  [](#prop-linear-oracle-strongly-convex-sets-model), are proved in the modules under `Proof/` and
  audited with them, but are not stated on this page.

The modules under `Proof/` are the formalization that accompanies the manuscript, with namespace and
module headers adapted to this archive. It was checked there against a statement-only file with the
comparator of Lean; the statements of this page were added on top of it.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/LinearOracleStronglyConvex/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/linear-oracle-strongly-convex-sets.md
```
