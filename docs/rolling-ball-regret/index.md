---
title: Rolling Balls and Optimal Online Regret with a Linear Minimization Oracle
---

```{include} ../_generated/provenance/rolling-ball-regret.md
```

:::{note}
This is the Lemmata entry for the forthcoming arXiv preprint
*Rolling Balls and Optimal Online Regret with a Linear Minimization Oracle*
by Nico Pelleriti and Sebastian Pokutta.
The Lean formalization covers the matching upper and lower regret bounds for every oracle budget,
both with and without a known rolling radius. For the one-call algorithm with a known radius,
we show how moving the ball center and a virtual iterate together controls the projection error.
:::

## Problem setting

In online convex optimization, a learner chooses a point $x_t$ in a compact convex set $C\subset\mathbb R^n$ before seeing the loss $f_t$. After each play the learner incurs $f_t(x_t)$ and observes a subgradient $g_t\in\partial f_t(x_t)$ of norm at most $L$. Regret compares the cumulative loss with that of the best fixed point in hindsight,

$$
\mathrm{Regret}_T=\sup_{u\in C}\sum_{t=1}^T\bigl(f_t(x_t)-f_t(u)\bigr).
$$

We study learners that access $C$ through a fixed **linear minimization oracle**,

$$
\mathrm{LMO}_C(d)\in\arg\min_{y\in C}\langle d,y\rangle.
$$

The learner knows a diameter bound $D$, starts at a public anchor $x_1\in C$ and may make up to $m$ calls before each later play. Each play must be **certified**, meaning feasible for every body consistent with the public information and replies so far.

Let $B$ be the closed Euclidean unit ball. A convex body $C$ admits an **inner rolling radius** $r>0$ if a ball of radius $r$ can touch every boundary point from inside. Equivalently, for every boundary point $y$ and outward unit normal $v$ at $y$,

$$
y-rv+rB\subseteq C.
$$

```{figure} ./figures/rolling-radius.svg
:name: fig-rolling-ball-regret-radius
:width: 390px
:alt: A polygonal core inside a rounded body. Two equal balls touch the boundary from inside, one on the bottom edge and the other on a circular arc.

The same ball fits along a flat face and around a rounded corner. At $y$ its center is $c=y-rv$, where $v$ is perpendicular to the supporting plane and points outwards.
```

The possible centers form a compact convex set $K$, the **core**. The union of their balls is convex and contains the entire boundary of $C$, so

$$
K=\{c:c+rB\subseteq C\},\qquad C=K+rB.
$$

For $d\ne 0$, translating the minimizers of $\langle d,\cdot\rangle$ on $K$ by $-rd/\|d\|$ gives all minimizers on $C$ [@pokutta2026smoothness, Lemma 2.4].

(sharp-regret)=
## Main results

With one oracle call per round, the optimal regret on general convex bodies is $\Theta(LD T^{3/4})$ [@hazan2012projection; @weibel2026t3].

We prove that for any fixed $0<r/D<1/2$, one call per round suffices for optimal regret $\Theta(LD\sqrt T)$ when the learner knows $r$. If the learner knows only that some positive rolling radius exists, we show that the extra factor $\log(2T)$ is unavoidable and give an algorithm that attains the sharp rate $\Theta(LD\sqrt T\log(2T))$.

```{prf:theorem} Known and unknown radius
:label: thm-rolling-ball-regret

Since $C=K+rB$, the core has diameter at most $D-2r$. Put $s=(D-2r)(mT)^{-1/4}$. The minimax expected regret, uniformly over all dimensions, is

$$
\Theta\!\left(L\left[D\sqrt T+\frac{Ts^2}{r}\,\phi(r/s)\right]\right),
$$

where

$$
\phi(z)=
\begin{cases}
\min\{z,1\} & r\text{ known},\\
\log(1+z) & r\text{ unknown}.
\end{cases}
$$

The given radius need not be maximal. At $2r=D$ the body is a ball and the second term is zero. When only the existence of a positive radius is known, a single learner attains the bound simultaneously for every admitted $r$.

Both upper bounds are deterministic and hold against adaptive losses. The matching lower bounds hold for randomized learners on fixed instances, even with a unique minimizer in every nonzero direction.
```

For $r\le s$, the oracle term has order $LTs$ in both models. Once $r>s>0$, it drops to order $LTs^2/r$ for a known radius, with an additional factor of $\log(1+r/s)$ for an unknown radius.

```{prf:corollary} Calls for square-root regret
:label: cor-rolling-ball-regret-budget

Fix $0<r/D<1/2$. One call per round suffices for square-root regret when $r$ is given. With an unknown radius and $m$ calls per round, the optimal regret is

$$
\Theta\!\left(LD\sqrt T\left[1+\frac{\log(2T)}{\sqrt m}\right]\right).
$$

Thus $\Theta(\log^2(2T))$ calls per round are necessary and sufficient for square-root regret.
```

The logarithmic factor arises because the learner must certify each play without knowing the radius.

(what-does-an-oracle-reply-certify)=
## Certification from oracle replies

For a unit direction $v$, the reply $y=\mathrm{LMO}_C(-v)$ gives a supporting plane with outward normal $v$. Knowing $r$ turns this one point into an entire ball of feasible plays, $y-rv+rB$. Without a lower bound on $r$, the same replies can come from bodies arbitrarily close to the hull of the observed points.

:::::{figure}
:name: fig-rolling-ball-regret-certification

::::{grid} 1 1 2 2
:::{grid-item}
![The two replies certify tangent balls of radius r and their convex hull, shaded blue.](./figures/certification-known.svg)
:::
:::{grid-item}
![With an unknown radius, the anchor and the same two replies certify only their orange triangle.](./figures/certification-unknown.svg)
:::
::::

With $r$ known, the replies $y_1,y_2$ certify both tangent balls and their convex hull in blue. Without a lower bound on $r$, only the orange triangle $H$ is certified.
:::::

```{prf:lemma} Certification without a radius
:label: lem-rolling-ball-regret-hull

If only the existence of a positive radius is known, the certified set after finitely many queries is exactly the convex hull $H$ of the anchor and the replies.
```

```{prf:proof} of [](#lem-rolling-ball-regret-hull)
:nonumber:

Every consistent body contains $H$. In one such body $K+rB$, write the anchor and replies as $y_i=c_i+rv_i$ with $c_i\in K$ and $v_i\in B$. For $0<\varepsilon<r$ the body

$$
C_\varepsilon=\operatorname{conv}\{y_i-\varepsilon v_i\}_i+\varepsilon B
$$

contains all $y_i$ and lies in $K+rB$. Each reply therefore remains optimal for its original query. Since $C_\varepsilon\subseteq H+2\varepsilon B$, letting $\varepsilon$ tend to zero proves the claim.
```

(the-algorithm-and-its-proof)=
## Geometric correction with a known radius

Suppose $r$ is known and $0<r/D<1/2$ is fixed. After a gradient step of length $D/\sqrt T$ to a target $w$, finding a certified point $p$ with $\|p-u\|^2\le\|w-u\|^2+2D^2/T$ for every $u\in C$ can require $\Omega(\sqrt T)$ oracle calls. Our algorithm achieves optimal regret with one call per round by allowing the target itself to move.

We build on an offline method that moves the center of an inner ball by a Frank–Wolfe step and projects the gradient step onto that ball [@pokutta2026smoothness, Algorithm 1]. We keep a virtual iterate $z$ and a certified ball $k+rB$. We project $z$ only to choose the play. The next gradient step starts from the corrected $z$.

**The cancellation.** Suppose $b=\|z-k\|>r$. In the direction $v=(z-k)/b$, the reply $y=\mathrm{LMO}_C(-v)$ certifies a new center $c=y-rv$. Moving $k$ toward $c$ may take it farther from the comparator $u\in C$. We track both distances to $u$ in one potential,

$$
V_u(z,k)=\tfrac12\bigl(\|z-u\|^2+\|k-u\|^2\bigr).
$$

Write $d=c-k$. If we add $\lambda d$ to $k$ and subtract it from $z$, the comparator cancels from the terms linear in $d$. The coefficient of $\lambda$ in the potential decrease is

$$
\langle d,z-u\rangle-\langle d,k-u\rangle=\langle d,z-k\rangle.
$$

This gain vanishes when $c=k$, even though $z$ lies outside the ball. We therefore also move $z$ toward $k$ by a fraction $\lambda$ of $z-k=bv$. Together the two moves give

$$
\boxed{\begin{aligned}
k^+&=k+\lambda d,\\
z^+&=z-\lambda(d+bv).
\end{aligned}}
$$

**Choosing the step size.** The extra move adds $b\langle v,z-u\rangle$ to the coefficient of $\lambda$. Since $d+z=y+(b-r)v$, the full coefficient satisfies

$$
\begin{aligned}
b\langle v,d+z-u\rangle
&=b\bigl(b-r+\langle v,y-u\rangle\bigr)\\
&\ge b(b-r).
\end{aligned}
$$

Here $y$ maximizes $\langle v,\cdot\rangle$ over $C$. Since $\|d\|\le D$, the quadratic cost is at most $\tfrac12\lambda^2(b+2D)^2$. Thus $\lambda=\tfrac{b(b-r)}{(b+2D)^2}$ maximizes the guaranteed decrease.

:::::{figure}
:name: fig-rolling-ball-regret-correction

::::{grid} 1 1 2 2
:::{grid-item}
![A support point y in direction v certifies a new ball centered at y minus r times v.](./figures/correction-support.svg)
:::
:::{grid-item}
![The green center moves toward the new certificate. The purple iterate moves back, and the orange dashed arrow projects it onto the updated ball.](./figures/correction-step.svg)
:::
::::

The solid arrows show the updates to $k$ and $z$, enlarged for clarity. The dashed arrow projects $z^+$ onto the new ball to give the play $x$.
:::::

```{prf:algorithm} Geometric correction with known radius
:label: alg-rolling-ball-regret

**Input** $T$ rounds, $m$ calls per round, $D,r,\eta$ and anchor $\bar x$.

1. **Play** $x_1\gets\bar x$. **If** $T=1$, **stop**.
2. $z\gets k\gets\mathrm{LMO}_C(-e_1)-re_1$
3. **For** $t=2,\ldots,T$ **do**
4. $\;$ **Repeat** up to $m$ times
5. $\quad\; b\gets\|z-k\|$. **If** $b\le r$, **break**.
6. $\quad\; v\,{\gets}\,(z-k)/b,\; y\,{\gets}\,\mathrm{LMO}_C(-v)$
7. $\quad\; d\,{\gets}\, y-rv-k,\; \lambda\,{\gets}\,\tfrac{b(b-r)}{(b+2D)^2}$
8. $\quad\; z\,{\gets}\, z-\lambda(d+bv),\; k\,{\gets}\, k+\lambda d$
9. $\;$ **Play** $x_t\gets\Pi_{k+rB}(z)$, observe $g_t$.
10. $\;\; z\gets z-\eta g_t$
```

Line 2 initializes $z=k$ using the first coordinate vector $e_1$, so round two needs only one call. For one call per round and fixed $r/D>0$, take $\eta=D/(L\sqrt T)$.

(rolling-ball-regret-animation)=
**One call per round** (linear losses, $r=0.42$, $T=9$, $L=1$). The animation starts at round four on the polygon above and ↺ returns to the anchor.

```{anywidget} ./widgets/correction.mjs
:css: ./widgets/correction.css
{}
```

```{prf:lemma} Progress in one round
:label: lem-rolling-ball-regret-correction

Let $(z,k)$ and $(\hat z,\hat k)$ be the states before and after the inner loop of [](#alg-rolling-ball-regret). If $k\in K$, then $\hat k\in K$. Write $E=\max\{0,\|\hat z-\hat k\|-r\}$ for the distance from $\hat z$ to the final ball. For every $u\in C$,

$$
\begin{aligned}
&V_u(z,k)-V_u(\hat z,\hat k)\\
&\qquad\ge\frac{mE^2}{2}\left(\frac{r+E}{r+E+2D}\right)^2.
\end{aligned}
$$
```

```{prf:proof} of [](#lem-rolling-ball-regret-correction)
:nonumber:

Since $0<\lambda<1$, the new center lies on the segment from $k$ to $c$ in $K$. Substituting the chosen step size into the bound above gives a decrease of at least

$$
\begin{aligned}
&\lambda b(b-r)-\tfrac12\lambda^2(b+2D)^2\\
&\qquad=\tfrac12(b-r)^2\left(\frac b{b+2D}\right)^2.
\end{aligned}
$$

The oracle also gives $\langle v,d\rangle\ge0$ since $k+rv\in C$. Thus

$$
\begin{aligned}
&\|z^+-k^+\|^2=\|bv-\lambda(bv+2d)\|^2\\
&\quad\le b^2-2\lambda b^2+\lambda^2(b+2D)^2\le b^2.
\end{aligned}
$$

If $E>0$, all $m$ corrections took place and each started with $b\ge r+E$. Substituting this lower bound into both increasing factors and summing proves the claim. If $E=0$, nonnegative progress suffices.
```

The guaranteed decrease has order $mE^4/D^2$ for $r\le E\le D$. For $E\le r$ it has order $mr^2E^2/D^2$. The key is that projection adds at most $LE$ to the linearized loss, while the potential decrease is at least quadratic in $E$.

**Why one call suffices.** For $m=1$ the lemma gives a decrease of at least $\gamma E^2$ with $\gamma=\tfrac12(r/(r+2D))^2$. Write $V_t$ for the potential before correction. Expanding the square in the gradient step and using $\|g_t\|\le L$ gives

$$
\begin{aligned}
\langle g_t,x_t-u\rangle
&\le \frac{V_t-V_{t+1}}{\eta}+\frac{\eta L^2}{2}\\
&\quad+LE-\frac{\gamma E^2}{\eta}.
\end{aligned}
$$

The correction offsets the cost of projecting since $LE-\gamma E^2/\eta\le\eta L^2/(4\gamma)$. The potential telescopes from $V_2\le D^2$. Adding at most $LD$ for the anchor gives $O(LD\sqrt T)$ regret for fixed $r/D>0$.

**Why the dependence on $r$ is sharp.** Place a hard instance for general convex bodies [@weibel2026t3] in a hyperplane, scale it to diameter $D-2r$ and add $rB$. One base call simulates a rounded call. The hull of the base replies and anchor, enlarged by $rB$, is consistent with the rounded replies. Thus every certified play lies within $r$ of a certified base play.

Let $e$ be a unit normal to the hyperplane. Replace each base loss direction $g_t$ by $e+\varepsilon g_t$. The base regret scales linearly in $\varepsilon$. Shift the comparator by $-re$. The learner can then gain at most $r(\sqrt{1+\varepsilon^2}-1)\le r\varepsilon^2/2$ per round from the ball before normalization. Taking $\varepsilon$ a small constant times $\min\{1,s/r\}$ gives the lower bound $\Omega(LT\min\{s,s^2/r\})$ for the oracle term.

(the-price-of-an-unknown-radius)=
## Learning with an unknown radius

**Approximating a ball with replies.** A guess $b$ can guide queries, but every play must stay in the hull. Even when the guess is valid and a reply has the form $y=c+bv$, replacing $v$ by another unit vector may take the play outside the hull.

Our algorithm averages replies to approximate a target shared by a block of rounds. Each time the block is halved, it freezes half of the remaining entries and revises the others using newer gradients. If the entries still open to revision have total weight $\rho$, their balls contribute a ball of radius $a=b\rho$ to the weighted sum.

```{prf:lemma} Tangential motion
:label: lem-rolling-ball-regret-tangent

Let $a>0$, $\|v\|=1$ and $u\perp v$. Moving by $u$ along the tangent plane at $av$ leaves a gap

$$
\begin{aligned}
\delta&=\operatorname{dist}(av+u,aB)\\
&=\sqrt{a^2+\|u\|^2}-a\le\frac{\|u\|^2}{2a}.
\end{aligned}
$$
```

```{prf:proof} of [](#lem-rolling-ball-regret-tangent)
:nonumber:

By Pythagoras, $\|av+u\|^2=a^2+\|u\|^2$. The nearest point on the ball lies on the same ray, so $\delta=\|av+u\|-a$. Multiplying by $\|av+u\|+a\ge 2a$ gives $\|u\|^2$.
```

```{figure} ./figures/tangential-motion.svg
:name: fig-rolling-ball-regret-tangent
:width: 390px
:alt: The tangent displacement u ends outside the ball. The short orange segment along the ray from the origin is the distance back to the ball.

The orange gap $\delta$ is at most $\|u\|^2/(2b\rho)$. Halving the weight $\rho$ doubles the coefficient of the squared displacement.
```

Halving the block length compensates for this factor of two. At each scale the averaging blocks are disjoint, so we can bound the sum of squared movements by one telescoping sum. Each scale costs the same order, giving the logarithm.

**Choosing the guess.** Start with a regret budget of order $LD\sqrt T$ and choose the smallest radius whose bound fits it. One call minimizing the cumulative gradient of the current phase evaluates its linearized regret exactly. If the budget is exceeded, double it and restart at the anchor. Testing on alternate rounds leaves calls for updates even when $m=1$. A valid guess cannot fail the test, so the geometric sum of the budgets costs only a constant factor.

**Why the logarithm is necessary.** The losses test each play against averages of orthogonal signals over nested time windows. One comparator contains all the signals. Each new core point carries a private direction, and a single query can reveal at most one of them. After seeing the replies, we weight the tests to obtain one linear inequality valid for every reply, hence for every certified play. The losses stay fixed throughout. A constant fraction of the total weight survives across the scales, giving the same logarithm.

```{literalinclude} ../../lean/Lemmata/RollingBallRegret/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/rolling-ball-regret.md
```
