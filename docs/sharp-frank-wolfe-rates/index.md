---
title: Sharp Frank–Wolfe rates on uniformly convex balls
---

```{include} ../_generated/provenance/sharp-frank-wolfe-rates.md
```

Halbey, Roux and Pokutta [@halbey2026curvature] found a single slow Frank–Wolfe trajectory for every $p\ge3$. What happens for $2<p<3$, for a general Hölder error bound, or when the step size is fixed in advance? The table gives the primal error $e_t=f(x_t)-f^\star$ of the current iterate. Write $B_p$ for the planar unit $\ell_p$ ball and $\alpha=p/(p-2\theta)$ for the exponent corresponding to a Hölder error bound of order $\theta$.

| Section | Primal error | Setting |
| --- | --- | --- |
| [Quadratic lower bound](#sec-sharp-rates-quadratic) | $e_t\sim A_p\,t^{-p/(p-1)}$ | $2\le p<3$. One selected start works for both exact line search and the $L=2$ short step. |
| [Hölder error bounds](#sec-sharp-rates-holder) | $e_t\sim c\,t^{-\alpha}$ | Every finite $p\ge2$ and $0<\theta\le1/2$. Each rule has a horizon-independent start. |
| [Harmonic steps](#sec-sharp-rates-harmonic) | $e_t\sim(3/8)^{2/3}t^{-4/3}$ | Squared distance to $e_1$ on $B_4$, from $x_0=(0,1/2)$. |
| [Log-adaptive steps](#sec-sharp-rates-log) | $e_t\sim4^{-4/3}(\log t/t)^{4/3}$ | The same quadratic and the same $x_0$. |
| [Prescribed open-loop runs](#sec-sharp-rates-prescribed) | $e_t\sim c\,\gamma_t^\alpha$ | All the above $p,\theta$. From $x_0=(0,1/2)$, with an objective chosen for the schedule. |
| [Weak-growth upper bound](#sec-sharp-rates-weak) | $e_t=O((\log t/t)^\beta)$ | Canonical log rule under strong zero-growth and weak $r$-growth, with $\beta=\min\{1/(1-r),2\}$. |
| [Critical harmonic endpoint](#sec-sharp-rates-critical) | $e_t=O(t^{-2})$ | Every canonical harmonic run under the geometric hypotheses $p=2$, $\theta=1/2$. |
| [Away and pairwise steps](#sec-sharp-rates-active) | $e_T\ge c\,T^{-\alpha}$ | Fixed ball and objective. For each large $T$ choose a two-atom start. Away-step FW also has a matching upper bound. |

Here $c>0$ may depend on the instance and rule. The quadratic leading constant is
$$
A_p=\left(\frac{p+1}{p}\right)^2
    \left(\frac{p}{4(p-1)}\right)^{p/(p-1)}.
$$

The [Frank–Wolfe core](../frank-wolfe-core/index.md) supplies the definitions of an oracle, a run and a Hölder error bound. The [proofs below](#sec-sharp-rates-proof-details) give the trajectory constructions and estimates. The [finite-prefix checker](check_entry.py), [invariant-rectangle checker](check_rectangles.py) and [numerical experiments](check_numerics.py) accompany the entry.

(sec-sharp-rates-quadratic)=
## The quadratic lower bound

Minimize $f(x)=\|x-e_1\|_2^2$ on $B_p$, where $e_1=(1,0)$. Write $u=1-x_1$ and $y=|x_2|/u^{2-1/p}$. The [curvature lower-bound entry](../frank-wolfe-curvature-lower-bounds/index.md) gives the exact recurrence in [](#prop-frank-wolfe-curvature-lower-bounds-one-step). At its fixed point $C=(p/(p+1))^{(p-1)/p}$, the limiting transverse derivative is $-2/(p-1)$. For $2\le p<3$ its magnitude exceeds one. A small interval around $C$ maps across itself in reverse order. Nested intervals of initial ordinates select a single orbit that stays inside for all time, and backward expansion forces $y_t\to C$.

The reusable theorem `Lemmata.FWSharpRates.strip_orbit` applies to continuous strip maps in either crossing orientation. Its initializer is independent of the horizon. Confinement to a plane gives the same constant in each fixed dimension at least two. The complementary $p\ge3$ result is [](#thm-frank-wolfe-curvature-lower-bounds-lower-bound).

```{prf:theorem} The quadratic leading term
:label: thm-sharp-frank-wolfe-rates-quadratic

For every $2\le p<3$ and every sufficiently small initial horizontal displacement $u_0>0$, there exists a planar run from a feasible ordinate which obeys both exact line search and the global $L=2$ short step. Its normalized objective $t^{p/(p-1)}f(x_t)$ tends to
$$\left(\frac{p+1}{p}\right)^2\left(\frac{p}{4(p-1)}\right)^{p/(p-1)}.$$
The supporting theorem `quadratic_both_rules` gives the universal conclusion over runs from that initializer in every fixed dimension at least two.
```

```{literalinclude} ../../lean/Lemmata/FWSharpRates/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

(sec-sharp-rates-holder)=
## Sharp rates under Hölder error bounds

A Hölder error bound of order $\theta$ means $\operatorname{dist}(x,X^\star)\le\mu(f(x)-f^\star)^\theta$ for some $\mu>0$. On $B_p$ take $a=1/\theta\ge2$ and the objective
$$
f(1-u,w)=(2/a)|u|^a+w^2.
$$
Write $m=a-2/p$, $q=p/(p-1)$, and use $\sigma=1$ for exact line search or $\sigma=2/L$ for a short step with a valid fixed smoothness constant. The limiting transverse ordinate $C$ and the radial coefficient $K$ satisfy
$$
 C^q=\frac{\sigma}{2-\sigma+\sigma/p},\qquad K=2C^{2-q}(1-C^q/p).
$$
The radial decrement is asymptotic to $K u^{1+m}$. Hence $e_t\sim(2/a)(mKt)^{-a/m}$, with $a/m=\alpha$. This attains the upper exponent in [Frank–Wolfe over uniformly convex sets](../frank-wolfe-uniformly-convex-sets/index.md), [](#thm-frank-wolfe-uniformly-convex-sets-heb-rate), corresponding to Theorem 2.9 of @kerdreux2020projection.

The power objective is smooth on the constraint. A matched quadratic continuation outside a fixed normal neighborhood makes $L=a$ the least global smoothness constant for the rescaled objective, and gives both rules the same leading coefficient. At $p=3$ the [moving-interval argument](#sec-sharp-rates-details-prop-neutral) gives the common explicit initializer $y_0=C+5Cu_0/24$.

```{prf:theorem} A power in the normal coordinate
:label: thm-sharp-frank-wolfe-rates-heb

For $a\ge2$ and $p\ge2$, the planar objective $(2/a)|1-x_1|^a+x_2^2$ has the unique minimizer $e_1$ on $B_p$ and satisfies the archive’s Hölder error bound with exponent $1/a$.
```

```{prf:theorem} The interior line-search root
:label: thm-sharp-frank-wolfe-rates-root

On a compact set of positive transverse coordinates with positive limiting normal displacement coefficient, the normalized root converges uniformly to its zero-radius value. The proof uses the actual oracle and the signed derivative along its segment.
```

```{prf:theorem} Actual trajectories in the attracting range
:label: thm-sharp-frank-wolfe-rates-attracting

If the magnitude of the transverse fixed-point derivative is less than one, either prescribed rule has a run starting at $y_0=C$, for each sufficiently small positive $u_0$. With $m=a-2/p$, its objective times $t^{a/m}$ tends to $(2/a)(mK)^{-a/m}$ with the stated rule-dependent $C,K$.
```

```{prf:theorem} The sharp HEB rate for actual runs
:label: thm-sharp-frank-wolfe-rates-sharp-heb

For every finite $p\ge2$, $0<\theta\le1/2$, and $L\ge\max\{2,2(a-1)2^{a-2}\}$ with $a=1/\theta$, the unit planar power ball and the separable objective satisfy the archive's uniform convexity, smoothness and HEB assumptions. Every greater HEB exponent fails. For either rule and each sufficiently small positive $u_0$, some feasible ordinate gives an infinite run with $t^{p/(p-2\theta)}(f(x_t)-f^*)\to(2/a)[(a-2/p)K]^{-p/(p-2\theta)}>0$. The fixed point and $K$ depend on the rule and $L$.
```

```{prf:theorem} The matching geometric upper theorem
:label: thm-sharp-frank-wolfe-rates-upstream-upper

For the two concrete rules, the existing uniform-convexity HEB theorem gives its original finite-time bound and burn-in, under its ambient smoothness assumption. The proof passes both rules through the core sufficient-decrease predicate. The [quadratic continuation](#sec-sharp-rates-details-instance) gives an ambient extension preserving the unmodified power objective on the entire feasible ball.
```

(sec-sharp-rates-open-loop)=
## Open-loop steps

(sec-sharp-rates-harmonic)=
### Harmonic steps on the quartic ball

Take $\gamma_t=2/(t+2)$, including the full step at $t=0$ in the archive’s [open-loop definition](../frank-wolfe-open-loop-acceleration/index.md). On $B_4$, start the quadratic $f(x)=(1-x_1)^2+x_2^2$ at $x_0=(0,1/2)$. Then
$$
 \lim_{t\to\infty}t^{4/3}e_t=(3/8)^{2/3}.
$$
After 998 steps, outward-rounded integer arithmetic places this run inside an invariant rectangle. A contracting transverse map and a scalar radial drift give the limit. The current iterate attains the primal upper rate in Theorem 4.1 via Proposition 4.3 of @wirth2023accelerated. The [prefix checker](check_entry.py) and [rectangle checker](check_rectangles.py) reproduce the finite bounds.

```{prf:theorem} A first-step enclosure on the quartic ball
:label: thm-sharp-frank-wolfe-rates-first

At $(u,v)=(1,1/2)$ and $\gamma=1$, the signed quartic recurrence has $u^+\in[0.06,0.10]$ and $v^+\in[-0.75,-0.71]$. Both canonical schedules use this first step. The generic prefix theorem accepts per-step enclosures for any length.
```

(sec-sharp-rates-prescribed)=
### Prescribed runs for either schedule

Choose $\gamma_t=\ell/(t+\ell)$ for any $\ell>1$, or choose the canonical log rule below. For every finite $p\ge2$ and $a=1/\theta\ge2$, the [inverse construction](#sec-sharp-rates-details-interpolation) gives a separable convex objective with globally Lipschitz gradient and exact Hölder exponent $\theta$ on $B_p$. From the fixed start $(0,1/2)$, its unique oracle generates an infinite run with $e_t\sim c\,\gamma_t^\alpha$, $c>0$. The objective can depend on the schedule. Interpolation fixes the derivative at each prescribed iterate so that its gradient exposes the required atom.

On the elementary power objective from the [Hölder section](#sec-sharp-rates-holder), the same canonical start works in a neighborhood of $(p,a)=(4,2)$. For every $p>2$ and $a\ge2$, suitable starts at a sufficiently late schedule index give pointwise equivalents on that objective. The [interpolation proof](#sec-sharp-rates-details-interpolation) constructs the knots, and the [scaled dynamics](#sec-sharp-rates-details-open-simple) control the tails. The formal results below give the oracle and the leading constant once the knot hypotheses hold.

```{prf:theorem} Prescribing the oracle by its normal
:label: thm-sharp-frank-wolfe-rates-inverse

If the derivative at each prescribed node is a positive multiple of the inward normal of the chosen unit power-sphere atom, admissible step sizes, initial feasibility and affine updates imply the archive’s Frank–Wolfe run predicate. The proof derives minimization over the entire ball.
```

```{prf:theorem} The leading objective constant from derivative knots
:label: thm-sharp-frank-wolfe-rates-node-rate

For monotone derivative interpolation and sequences satisfying the stated node asymptotics, integration and the tracked normal displacement imply the leading objective constant. The existence of schedules and interpolants satisfying the hypotheses follows from the [interpolation construction](#sec-sharp-rates-details-interpolation).
```

(sec-sharp-rates-critical)=
### The critical harmonic endpoint

For $p=2$, $\theta=1/2$ and $\gamma_t=2/(t+2)$, the published weak-growth comparison gives $O(t^{-2+\varepsilon})$ for each $\varepsilon>0$. The geometric argument gives $O(t^{-2})$ for the current iterate.

```{prf:theorem} The critical harmonic corner
:label: thm-sharp-frank-wolfe-rates-critical

For a compact set uniformly convex of power two, assume convexity, differentiability, the smoothness inequality on the set, a positive smoothness constant, a minimizer and a half-power error bound. Every run with $\gamma_t=2/(t+2)$ satisfies $f(x_t)-f^*\le K/(t+1)^2$ eventually.
```

(sec-sharp-rates-log)=
## Log-adaptive steps

Use the [canonical log schedule](../frank-wolfe-log-adaptive-open-loop/index.md) of @wirth2025adaptive,
$$
 \gamma_t=\frac{2+\log(t+1)}{t+2+\log(t+1)}.
$$
From the same $x_0=(0,1/2)$ on the same $B_4$ quadratic as in the [harmonic example](#sec-sharp-rates-harmonic),
$$
 e_t\sim 4^{-4/3}(\log t/t)^{4/3}.
$$
Dividing the two equivalents gives $e_t^{\rm log}/e_t^{\rm harm}\sim6^{-2/3}(\log t)^{4/3}$. The [prefix checker](check_entry.py) encloses 499 steps using integer arithmetic and a rational series for the logarithm with a tail bound. An invariant rectangle then gives the infinite-time limit.

(sec-sharp-rates-weak)=
### The pointwise upper bound under weak growth

Assume the archive’s [strong zero-growth and weak $r$-growth conditions](../frank-wolfe-affine-invariant-open-loop/index.md), where $0\le r<1$, and put $\beta=\min\{1/(1-r),2\}$. For the log rule the bound is
$$
 e_t=O(\gamma_t^\beta)=O\bigl((\log t/t)^\beta\bigr).
$$
The explicit log specialization of Theorem 4.1 of @wirth2025adaptive contains an additional factor $(\log t)^{1/(1-r)}$. Above a power threshold the error contracts, and below it the smooth remainder fits the same inductive bound. The [general step-size estimate](#sec-sharp-rates-details-weak-upper) gives $e_t=O(\gamma_t^\beta)$ for steps in $(0,1]$ with $\limsup_t(\gamma_{t+1}^{-1}-\gamma_t^{-1})<1/\beta$. On the quartic quadratic, $r=1/4$ gives $\beta=4/3$, exactly the order attained above.

```{prf:theorem} Pointwise log-adaptive upper bound
:label: thm-sharp-frank-wolfe-rates-log

Let $0\le r<1$. Under strong zero-growth and weak growth with exponent $r$, the error of the current iterate under the canonical log rule is at most $K\gamma_t^{\min(1/(1-r),2)}$ for some $K>0$ and all $t\ge7$. The two growth constants may differ.
```

(sec-sharp-rates-active)=
## Away steps and pairwise transfers

The algorithm maintains a point and a convex representation. With exact line search or a capped short step, fix the planar ball $B_p$, the anisotropic objective and all smoothness and error-bound constants. For every sufficiently large horizon $T$, two initial chord atoms and their weights give
$$
 e_T\ge cT^{-\alpha}
$$
for maintained away-step or pairwise Frank–Wolfe. The initialization may depend on $T$. Counting drop steps gives the matching away-step upper bound $e_T=O(T^{-\alpha})$ for bounded initial support. A matching general pairwise upper bound and a sharp lower asymptotic from one fixed maintained initialization remain open.

The two initial extreme atoms can be supplied or obtained by two setup oracle calls. The [archive’s away-step and pairwise algorithms](../away-step-frank-wolfe/index.md) specify the weight updates. Their `IsAFWRun` and `IsPFWRun` predicates use a finite global vertex set and a singleton initialization. For the curved two-atom problem, the [active-set proof](#sec-sharp-rates-details-away) specifies the selection rule, cap and coefficient updates and proves the finite-horizon lower bound. The formal results below give the axial recurrence, transfer budget and representation invariant. The lower bound of @grimmer2026lower uses a different oracle model, with span and history-hull restrictions.

```{prf:theorem} Sharp constant for the axial recurrence
:label: thm-sharp-frank-wolfe-rates-axial

For $a>2$, $c>0$ and sufficiently small $u_0>0$, let $u_{t+1}=u_t(1-cu_t^{a-2})$. Then $t^{a/(a-2)}(2/a)u_t^a$ tends to $(2/a)[(a-2)c]^{-a/(a-2)}$. On the two-atom axial example, $c=2/L$ for classical away and pairwise short steps.
```

```{prf:theorem} Summing the weight transferred off the original chord
:label: thm-sharp-frank-wolfe-rates-budget

A uniform per-step transfer budget yields a bound on total mass removed from the original chord up to the prescribed horizon. The selection and geometry estimates giving the per-step bound for the maintained algorithms are in the [finite-horizon argument](#sec-sharp-rates-details-thm-away-horizon).
```

```{prf:theorem} Maintained representations on convex domains
:label: thm-sharp-frank-wolfe-rates-representation

Given a feasible finite representation and an atom minimizing the derivative on the whole convex domain, either of the archive’s maintained short-step updates preserves feasibility and the representation. The archive’s finite-set invariant is applied to the union of the current support with the new atom.
```

(sec-sharp-rates-proof-details)=
## Proof details

(sec-sharp-rates-details-instance)=
### The instance and the statement

Write $B_p=\{x\in\mathbb R^2: |x_1|^p+|x_2|^p\le1\}$, $x^*=(1,0)$, $u=1-x_1$, $w=x_2$. All distances, smoothness constants, and short-step denominators below are Euclidean. The constraint is the unit ball of the $\ell_p$ norm. For $a=1/\theta\ge2$, take

$$
f_a(x)=\frac{2}{a}|u|^a+w^2,\qquad L_*=\max\{2,\;2(a-1)2^{a-2}\}.
$$ (eq-sharp-rates-details-obj)

At $x$, Frank–Wolfe chooses $v\in\arg\min_{v\in B_p}\langle\nabla f_a(x),v\rangle$, and takes $x^+=x+\gamma(v-x)$. Exact line search minimizes $f_a(x+\gamma(v-x))$ over $[0,1]$. The short step takes

$$
\gamma=\min\{1,\langle\nabla f_a(x),x-v\rangle/(L\|v-x\|_2^2)\}.
$$

Our runs have $x\ne v$. Define

$$
\begin{aligned}
q&=\frac p{p-1}, &s&=a-\frac1p, &m&=a-\frac2p,\qquad \kappa=2-\frac2p, \\
 \beta&=\begin{cases}1 &\text{exact line search},\\ 2/L &\text{short step},\end{cases}
 &C^q&=\frac{\beta}{2-\beta+\beta/p},&
 K&=2C^{\,2-q}\bigl(1-C^q/p\bigr).
\end{aligned}
$$ (eq-sharp-rates-details-constants)

(sec-sharp-rates-details-thm-main)=
#### Tuned infinite trajectories

Fix $2\le p<\infty$, $a\ge2$, and either exact line search or a short step with fixed $L\ge L_*$. The feasible set is $p$-uniformly convex, and $f_a$ is smooth and convex there with unique minimizer $x^*$ and exact Hölder error-bound exponent $1/a$.
There exists $\bar u>0$ such that for every $0<u_0\le\bar u$ there is $y_0>0$ for which $x_0=(1-u_0,y_0u_0^s)$ is feasible. From this point the run is unique, alternates the sign of $w_t$, and satisfies

$$
\frac{|w_t|}{u_t^s}\longrightarrow C,\qquad
 \frac{u_t-u_{t+1}}{u_t^{1+m}}\longrightarrow K,\qquad
 f_a(x_t)-f_a(x^*)\sim \frac2a(mKt)^{-a/m}.
$$ (eq-sharp-rates-details-main)

In particular $a/m=p/(p-2\theta)$, the exponent of the upper bound of Kerdreux, d'Aspremont, and Pokutta, Theorem 2.9 @kerdreux2020projection. The starting point is independent of the iteration horizon.

(sec-sharp-rates-details-cor-q)=
#### The quadratic leading constant

For $a=2$, exact line search and the short step with $L=2$ coincide. For every $2\le p<3$, on a tuned orbit,

$$
f_2(x_t)\sim (2\kappa C^2t)^{-2/\kappa}
 =\left(\frac{p+1}{p}\right)^2
   \left(\frac p{4(p-1)}\right)^{p/(p-1)} t^{-p/(p-1)} .
$$

This is the constant of Halbey–Roux–Pokutta, Theorem 4 @halbey2026curvature. The fixed point of the limiting map is repelling in this range.

**Geometry and error bound.**

The Hessian on $B_p$ is diagonal, with entries $2(a-1)|u|^{a-2}$ and $2$ (the first entry is $2$ for $a=2$). This proves convexity and $L_*$-smoothness. If global Lipschitz continuity of the gradient on all of $\mathbb R^2$ is required, continue the scalar normal term beyond $|u|=2$ by its quadratic Taylor polynomial in $|u|-2$ at $2$. This gives a globally convex $C^2$ extension with the same smoothness constant and the same values and gradients on $B_p$. For the error bound, $|w|\le1$ implies

$$
\|x-x^*\|_2^a\le 2^{a/2-1}(u^a+|w|^a)
 \le 2^{a/2-1}(a/2) f_a(x).
$$

The axis $w=0$ rules out every exponent larger than $1/a$; the objective vanishes only at $x^*$. For any prescribed HEB constant $\mu>0$ in $\|x-x^*\|_2\le\mu(f(x)-f^*)^{1/a}$, multiply $f_a$ by $(\mu_0/\mu)^a$, where $\mu_0=[2^{a/2-1}(a/2)]^{1/a}$. For the short step multiply $L$ by the same factor. The orbit is unchanged and the leading objective constant is multiplied by that factor.

For completeness, the scalar Clarkson inequality, summed in both coordinates, gives a midpoint gap of at least $2^{-p}\|x-y\|_p^p$ in $z\mapsto\|z\|_p^p$. Interpolating the midpoint with the nearer endpoint gives, for $z=\tau x+(1-\tau)y$,

$$
\|z\|_p^p\le 1-d,\qquad d=2^{1-p}\tau(1-\tau)\|x-y\|_p^p.
$$

Thus $1-\|z\|_p\ge d/p$. A Euclidean unit vector has $\ell_p$ norm at most one and $\|x-y\|_p^p\ge 2^{1-p/2}\|x-y\|_2^p$. A Euclidean ball of radius $\alpha\tau(1-\tau)\|x-y\|_2^p$ about $z$ is feasible with $\alpha=2^{2-3p/2}/p$. This verifies the uniform convexity convention in @kerdreux2020projection. Planar examples already witness the lower bound. In fixed dimension $d>2$ replace $w^2$ by $\sum_{i=2}^d x_i^2$, and initialize in the first two coordinates. The unique nonzero-gradient atom has zeros in the other coordinates. Norm equivalence only changes the geometric and HEB constants.

(sec-sharp-rates-details-scaled)=
### The exact scaled step

Write $\sigma=\operatorname{sgn}(w)$, $y=|w|/u^s>0$, and take $u>0$. The gradient is $2(-u^{a-1},w)$, so the absolute coordinate ratio is $y u^{1-1/p}$. Equality in Hölder's inequality gives the unique atom and its displacement

$$
\begin{aligned}
b&=(1+y^q u)^{-1/p},&
 v&=(b,-\sigma u^{1/p}y^{q-1}b),\\
 A&=1+(b-1)/u,&
 D&=y^{q-1}b+yu^m,&v-x&=(uA,-\sigma u^{1/p}D).
\end{aligned}
$$ (eq-sharp-rates-details-geo)

Here $(1-1/p)q=1$ and $(1-1/p)(q-1)=1/p$. In particular these formulas hold for $p=2$. Put $\gamma=u^m g$. At every step on which the signed expression $gD-y$ is positive and $1-\gamma A>0$, the sign flips and

$$
U=u(1-u^mg A),\qquad \Phi(u,y)=\frac{gD-y}{(1-u^m g A)^s}.
$$ (eq-sharp-rates-details-update)

At $u=0$ the continuous extensions are $b=1$, $A_0(y)=1-y^q/p$, $D_0(y)=y^{q-1}$. Indeed $(b-1)/u=-(y^q/p)\int_0^1(1+t y^q u)^{-1-1/p}\,dt$. The convergence is uniform on compact positive $y$-intervals.

For the short step, dividing the FW gap $2u^a(A+yD)$ by $L\|v-x\|_2^2$ gives the exact unclipped multiplier

$$
g_{\mathrm{SS}}=\beta\,\frac{A+yD}{D^2+A^2u^\kappa}.
$$

The exponent in the horizontal part of the squared norm is always $\kappa$. The exponent in $\gamma$ and in the correction term of $D$ is $m$.
For exact line search the directional derivative divided by $2u^a$ is

$$
H(u,y,g)=D^2g-yD-A(1-u^m g A)^{a-1}.
$$ (eq-sharp-rates-details-root)

To see this, the normal coordinate at $\gamma$ is $u(1-\gamma A)$, and the tangential coordinate is $\sigma u^s(y-gD)$. In the neighborhood used below $A>0$ and $A<1$, so the normal coordinate is positive on the entire feasible segment. The derivative of $H$ in $g$ is $D^2+(a-1)u^m A^2(1-u^mgA)^{a-2}>0$.

Fix a small compact interval about $C$ with $A_0>0$ and $y>0$. At $u=0$ the root is $g_1^0=(A_0+yD_0)/D_0^2>0$. Choose a constant $M$ strictly exceeding the maximum of these roots. For all small $u>0$, uniformly on this interval, $H(u,y,0)<0<H(u,y,M)$, $Mu^m<1$, and $1-Mu^m A>0$. Strict monotonicity gives a unique interior root, hence the exact segment minimizer. Continuity of this root, including at $u=0$, follows by taking convergent subsequences of roots in $[0,M]$ and using uniqueness at the limit. The short-step multiplier is a positive continuous quotient near the same compact interval and its step is also strictly less than one for small $u$. In both cases the multiplier has the uniform limit

$$
g_\beta^0(y)=\beta(A_0+yD_0)/D_0^2 .
$$

For $a=2$ equation [](#eq-sharp-rates-details-root) is linear and gives precisely the short-step formula with $\beta=1$, including its denominator. Thus [](#eq-sharp-rates-details-geo)–[](#eq-sharp-rates-details-update) recover the quadratic recurrence in the question and the one-step equations of @halbey2026curvature.

Taking the limit in the signed transverse update gives

$$
F_\beta(y)=\beta y^{1-q}-(1-\beta+\beta/p)y,\qquad
 F_\beta(C)=C,\qquad F_\beta'(C)=1-2q+\beta .
$$ (eq-sharp-rates-details-f)

The positive fixed point is unique. Since $C>0$, $A_0(C)>0$ and $g_\beta^0(C)>0$, an interval $J_+$ about $C$ and a cap $\bar u>0$ can be chosen so that all formulas above apply and $gD-y>0$ there. On $(0,\bar u]\times J_+$, for constants $0<k_-<k_+$,

$$
0<U<u,\qquad k_-u^{1+m}\le u-U=u^{1+m}gA\le k_+u^{1+m}.
$$ (eq-sharp-rates-details-radial)

After extension to $u=0$, $\Phi(0,y)=F_\beta(y)$. Feasibility holds throughout the initial strip for small $u$: its $p$-mass is at most $1-u+(\max J_+)^p u^{ap-1}<1$, since $ap-1>1$. The segment update preserves feasibility.

(sec-sharp-rates-details-select)=
### Selecting one infinite orbit

(sec-sharp-rates-details-lem-cover)=
#### Strip covering

Let $X$ be a topological space, $J=[l,r]$ with $l<r$, and $R:X\times J\to X$, $P:X\times J\to\mathbb R$ continuous. Suppose either $P(x,l)\ge r,\ P(x,r)\le l$ for all $x$, or $P(x,l)\le l,\ P(x,r)\ge r$ for all $x$. For each $x_0\in X$, some $y_0\in J$ gives an infinite orbit of $(R,P)$ in $X\times J$.

**Proof.**

Continuously clip the transverse output to $J$. Under the resulting self-map of $X\times J$ a point on either face stays on a face, and the initial points $(x_0,l),(x_0,r)$ occupy opposite faces at each time $n$. By the intermediate value theorem an initial $y\in J$ has clipped ordinate $(l+r)/2$ at time $n$. Every earlier raw transverse output was in $J$, since clipping an output outside $J$ puts the orbit on a face forever. The set of initial ordinates whose first $n$ raw outputs along the clipped dynamics lie in $J$ is closed in $J$, nonempty by this argument, and decreases with $n$. Compactness gives an ordinate in all these sets. Its entire orbit uses the original update. The initial closed sets may have several components. In particular, no monotonicity of the finite-time map in the initial ordinate is required.

One can equivalently keep closed crossing subintervals: on a path connecting opposite faces, take the first hit of the terminal face and the last hit of the initial face before it. The intervening path stays in $J$. Cutting again after applying the map gives nested parameter intervals. [Lemma](#sec-sharp-rates-details-lem-cover) uses the same intermediate value argument while allowing either orientation.

Let $d=F_\beta'(C)<0$. Any orbit in $J_+$ has $u_t\downarrow0$ by [](#eq-sharp-rates-details-radial); a positive limit would give a positive uniform decrement. Its additive transverse error $e_t=\Phi(u_t,y_t)-F_\beta(y_t)$ tends to zero by uniform convergence.

**Attracting case, $|d|<1$.**

Choose $J=[C-\delta,C+\delta]\subset J_+$ and $0<\rho<1$ so that $|F_\beta(y)-C|\le\rho |y-C|$ on $J$. Uniform convergence makes $\Phi(u,J)\subset J$ for all small $u$. Every initial $y_0\in J$ tracks $C$: taking the limsup in $|y_{t+1}-C|\le\rho|y_t-C|+|e_t|$ gives zero.

**Repelling case, $|d|>1$.**

For a symmetric sufficiently small $J$ and some $\lambda>1$, the divided difference $(F_\beta(y)-C)/(y-C)<-\lambda$ throughout $J\setminus\{C\}$. The endpoints strictly overshoot opposite faces; this persists for small $u$. Apply [Lemma](#sec-sharp-rates-details-lem-cover) with $X=(0,\bar u]$. On its orbit
$\lambda |y_t-C|\le |y_{t+1}-C|+|e_t|$. The bounded limsup must vanish. In particular at exact line search $d=-2/(p-1)$, so this argument includes both $p=2$ and $2<p<3$. The conclusion in this case is existential for each small $u_0$; it supplies neither a closed formula for $y_0$ nor an attraction basin.

**Neutral case, $d=-1$.**

Here $\beta=2(q-1)$ and $\beta C^{-q}=2/q$. Since $\beta\le1$ and $p<\infty$, one has $1<q\le3/2$. Writing $z=y-C$ gives

$$
F_\beta(C+z)-C=-z+Bz^2+Ez^3+O(z^4),\qquad
 B=(q-1)/C,\quad E=-(q-1)(q+1)/(3C^2).
$$

The map is analytic near $C>0$. Composing,

$$
F_\beta^{\,2}(C+z)=C+z-2(E+B^2)z^3+O(z^4)
 =C+z+\frac{4(q-1)(2-q)}{3C^2}z^3+O(z^4),
$$ (eq-sharp-rates-details-cubic)

where the superscript denotes composition. The coefficient is strictly positive. Choose a symmetric closed $J$ so small that $F_\beta(J)\subset\operatorname{int}J_+$ and the two-step drift has the sign of $z$ throughout $J\setminus\{C\}$. For small $u>0$, the *unclipped* first transverse iterate from $J$ lies in $J_+$, and the true second transverse iterate converges uniformly on $J$ to $F_\beta^2$ as $u\downarrow0$. This follows from $0<U\le u$, uniform one-step convergence on $J_+$, and uniform continuity of $F_\beta$ there. The second iterate sends the endpoints strictly outward on the same side. Apply [Lemma](#sec-sharp-rates-details-lem-cover) to this two-step map. Its even iterates stay in $J$; its odd iterates stay in $J_+$.
For any $0<\epsilon<\delta$, the continuous signed outward drift of $F_\beta^2$ has a positive minimum on $\epsilon\le|z|\le\delta$. At all sufficiently late even times the perturbation is smaller than half that minimum. An even iterate in this annulus would continue outward by at least that fixed amount at each two-step update until it left $J$, a contradiction. Thus $y_{2t}\to C$; continuity gives $y_{2t+1}\to C$. This handles $p=3$ under exact line search and all short-step neutral parameters.

(sec-sharp-rates-details-leading)=
### The leading term

At the fixed point $g_\beta^0(C)D_0(C)=2C$, so $g_\beta^0(C)A_0(C)=K$. Equation [](#eq-sharp-rates-details-radial) now gives the second limit of [](#eq-sharp-rates-details-main). Taylor expansion at $1$ yields

$$
u_{t+1}^{-m}-u_t^{-m}
 =u_t^{-m}\big[(1-u_t^m g_tA_t)^{-m}-1\big]\longrightarrow mK.
$$

Cesàro summation gives $u_t\sim(mKt)^{-1/m}$. Finally $w_t^2/u_t^a=y_t^2u_t^{2s-a}=y_t^2u_t^m\to0$; substituting into [](#eq-sharp-rates-details-obj) proves [Theorem](#sec-sharp-rates-details-thm-main). For $\beta=1$, $A_0(C)=C^q=p/(p+1)$ and $K=2C^2$, proving [Corollary](#sec-sharp-rates-details-cor-q). Strict convexity along the segment and uniqueness of the atom make every step from the selected initializer unique. Since the gap stays positive, each such run has a bound $c\,t^{-a/m}$ for every integer $t\ge1$, by adjusting $c>0$ over the finite prefix.

(sec-sharp-rates-details-matched)=
### A single global smoothness constant for both leading terms

There is an instance on which the standard short step with the *least global* smoothness constant has exactly the same leading term as exact line search for every $a\ge2$. The transverse quadratic sets this constant. For $a>2$ let $h=(a-1)^{-1/(a-2)}\in(0,1)$; for $a=2$ take $h=1$. Define, with $r=|u|$,

$$
\begin{aligned}
\varphi_a(u)&=
 \begin{cases}
  r^a,&0\le r\le h,\\
  h^a+a h^{a-1}(r-h)+\tfrac a2(r-h)^2,&r\ge h ,
 \end{cases} \\
 \widetilde f_a(1-u,w)&=\varphi_a(u)+\tfrac a2w^2.
\end{aligned}
$$ (eq-sharp-rates-details-matched)

(sec-sharp-rates-details-cor-matched)=
#### Matched smoothness constants

On $B_p$, consider exact line search and the standard short step with $L=a$ for $\widetilde f_a$. For both rules the conclusions of [Theorem](#sec-sharp-rates-details-thm-main) hold with

$$
C=\left(\frac{p}{p+1}\right)^{1/q},\qquad K=2C^2,\qquad
 \widetilde f_a(x_t)-\widetilde f_a(x^*)\sim (2m C^2t)^{-a/m},\qquad m=a-2/p .
$$

For $p>3$ both rules can start at $y_0=C$. At $p=3$ both can use the explicit initializer in [Proposition](#sec-sharp-rates-details-prop-neutral) below. For $2\le p<3$, the existence statement selects the initializer separately for each rule.

**Proof.**

At $h$ the value, first derivative and second derivative of the two branches agree since $(a-1)h^{a-2}=1$. The scalar curvature is $a(a-1)r^{a-2}$ on the inside and $a$ on the outside, including the quadratic case by continuity. The even extension is $C^2$ also at zero. Thus $0\preceq\nabla^2\widetilde f_a\preceq a I$ on $\mathbb R^2$; the transverse Hessian entry is always $a$, so $a$ is the exact Lipschitz constant. On $0\le r\le2$ put $c=(h/2)^a$. The inside branch satisfies $\varphi_a\ge c r^a$; the outside branch is at least $h^a\ge c r^a$. Since $|w|^a\le w^2$ on the ball,
$\|x-x^*\|_2^a\le2^{a/2-1}\widetilde f_a(x)/\min(c,a/2)$.
Along the normal axis near zero the gap is exactly $r^a$, proving sharpness of the exponent.

Shrink the cap to $u\le h$. All segments from the strip in the proof have $0<A<1$, so their entire normal coordinate range $u(1-\gamma A)$, $0\le\gamma\le1$, is contained in $[0,h]$. On each entire segment $\widetilde f_a=(a/2)f_a$. Exact line search therefore has the same local step as before. The short step with denominator $a\|v-x\|_2^2$ has numerator $a/2$ times the original gap, giving the normalized multiplier in [](#eq-sharp-rates-details-geo)–[](#eq-sharp-rates-details-update) with effective $\beta=1$. Applying the strip argument to each rule gives $C$ and $K$ as stated. Multiplication of the gap by $a/2$ changes its leading prefactor to one. Equivalently, $(2/a)\widetilde f_a$ has exact global smoothness constant $2$ and the prefactor $2/a$ from [](#eq-sharp-rates-details-main). For $p>3$ the attracting intervals for the two rules both contain $C$.

(sec-sharp-rates-details-prop-neutral)=
#### An explicit initializer for the neutral case

Let $p=3$ and use either rule from [Corollary](#sec-sharp-rates-details-cor-matched). For every sufficiently small $u_0>0$ a common starting ordinate is

$$
y_0=C+\frac{5C}{24}u_0,\qquad C=(3/4)^{2/3}.
$$

Each resulting orbit satisfies $y_t=C+O(u_t)$ and the full asymptotics of the corollary.

**Proof.**

Here $m\ge\kappa=4/3$. Treat $u,e=u^\kappa,v_0=u^m$ as independent parameters near $(0,0,0)$, and let $y$ vary in a closed interval about $C>0$. The functions $b,A$ in [](#eq-sharp-rates-details-geo) extend analytically in $(u,y)$, including the removable divided difference in $A$. Replace $u^\kappa,u^m$ by $e,v_0$ in the short-step quotient and in [](#eq-sharp-rates-details-root), [](#eq-sharp-rates-details-update). The denominators at $(0,0,0,C)$ are positive. For exact line search the $g$-derivative of the root equation there is $D_0(C)^2>0$, so the analytic implicit function theorem gives the unique local root. For either rule this constructs an analytic transverse function $P(u,e,v_0,y)$ on a neighborhood of that point. All derivatives used below are bounded on a smaller closed box in this neighborhood.

For $e=v_0=0$, both functions agree with $A/(y^{q-1}b)$. Expanding $b=1-y^q u/p+(p+1)y^{2q}u^2/(2p^2)+O(u^3)$ gives, after substitution of the parameters,

$$
\Phi(u,y)= F_1(y)+uH(y)+O(u^\kappa),\qquad
 H(y)=\frac{y}{p}+\frac{p-1}{2p^2}y^{q+1}.
$$

The remainder bound also holds after one or two derivatives in $y$. Indeed, on the smaller box, changes in $e,v_0$ cost $O(|e|+|v_0|)$ in each of these derivatives, and the one-variable Taylor remainder in $u$ at $e=v_0=0$ is $O(u^2)$.

Because $P_y(0,0,0,C)-1=-2$, the analytic implicit function theorem applied to $P-y=0$ gives a center $Y(u,e,v_0)$ for each rule. Write $Y_*(u)=Y(u,u^\kappa,u^m)$. The coefficient of $u$ is $H(C)/2=5C/24=:d_*$. In particular $Y_*(u)=C+d_*u+O(u^\kappa)$. The parameterization is $C^1$ from the right at zero with $Y_*'(0)=d_*$, so $|Y_*'(u)|\le1+d_*$ for all sufficiently small $u$. At $C$ one has $F_1''(C)=1/C$ and $H'(C)=13/24$. Consequently

$$
\Phi_y(u,Y_*(u))=-1+\bigl(F_1''(C)d_*+H'(C)\bigr)u+O(u^\kappa)
                 =-1+\tfrac34 u+O(u^\kappa).
$$

Continuity at the origin in the independent parameters bounds $|\Phi_{yy}|\le 2/C$ near the center. Take $b_*=C/16$ and shrink the cap until the last $O(u^\kappa)$ term is at most $u/8$. On $|y-Y_*(u)|\le b_*u$, the additional derivative variation is at most $u/8$. Hence $-1+u/2\le\Phi_y(u,y)\le-1+u<0$.

By further shrinking the cap, [](#eq-sharp-rates-details-radial) gives $0<u-U\le3 C^2u^{1+m}$ throughout the tube, since $gA\to2C^2$ at the center. The mean value theorem, first in $y$ and then in $u$, gives

$$
|\Phi(u,y)-Y_*(U)|\le (1-u/2)b_*u+(1+d_*)(u-U)\le b_*U .
$$

The final inequality follows by requiring $3C^2(1+d_*+b_*)u^{m-1}\le b_*/2$; here $m>1$. This proves invariance of the shrinking tube. The displayed affine initializer lies inside each rule's tube for small $u_0$, since its distance from either center is $O(u_0^\kappa)=o(u_0)$. Equation [](#eq-sharp-rates-details-radial) gives $u_t\downarrow0$ and the rate calculation applies.

(sec-sharp-rates-details-weak-upper)=
### A pointwise upper estimate for open-loop weak growth

Let $X$ be compact and convex and let $f$ be convex and differentiable on a neighborhood of $X$.
For $x\in X$, a minimizing linear-oracle atom $s$, and $0<\gamma\le1$, put

$$
e=f(x)-\min_X f,\quad G=\langle\nabla f(x),x-s\rangle,\quad
 D=f(x+\gamma(s-x))-f(x)+\gamma G.
$$

Convexity gives $0\le e\le G$. In the terminology of Wirth, Peña and Pokutta
@wirth2023accelerated, Definition 2.1, strong $(M_0,0)$-growth and weak
$(M,r)$-growth mean that for every such triple

$$
D\le M_0\gamma^2/2,\qquad D e^{1-r}\le M\gamma^2G/2 .
$$

We may take $M>0$ and $M_0\ge0$, enlarging a growth constant if necessary.

(sec-sharp-rates-details-thm-weak-point)=
#### The pointwise upper estimate

Assume these two growth conditions with $0\le r<1$.
Set $\alpha=1/(1-r)$, $\beta=\min(\alpha,2)$, and run Frank–Wolfe with
$0<\gamma_t\le1$. If $d_t=\gamma_{t+1}^{-1}-\gamma_t^{-1}$ satisfies
$\limsup_{t\to\infty}d_t<1/\beta$, then $e_t=O(\gamma_t^\beta)$.

**Proof.**

Choose $0<c<1$ and $T$ so that $\beta d_t\le c$ for $t\ge T$.
Write $h=[M/(2(1-c))]^\alpha$. If $e_t\ge h\gamma_t^\alpha$, then
$e_t>0$ and weak growth yields $D_t\le(1-c)\gamma_t G_t$. Consequently
$e_{t+1}=e_t-\gamma_t G_t+D_t\le(1-c\gamma_t)e_t$. Otherwise strong zero-growth yields
$e_{t+1}\le (h+M_0/2)\gamma_t^\beta$, including when $e_t=0$.
Since $1+d_t\gamma_t>0$, convexity of $s\mapsto(1+s)^{-\beta}$ on $s>-1$ gives

$$
\left(\frac{\gamma_{t+1}}{\gamma_t}\right)^\beta
 \ge 1-\beta d_t\gamma_t\ge1-c\gamma_t,\qquad
 \frac{\gamma_t}{\gamma_{t+1}}\le1+c/\beta .
$$

Thus each branch preserves $e_t\le K\gamma_t^\beta$ by induction, with
$K=\max\{e_T/\gamma_T^\beta,\,(h+M_0/2)(1+c/\beta)^\beta\}$.
The argument also covers decreasing reciprocals.

For the canonical log-adaptive rule, $1/\gamma_t=1+t/(2+\log(t+1))$.
The derivative of the last summand lies between zero and $1/(2+\log(t+1))$.
Thus $c=1/2,T=7$ suffice for every $\beta\le2$. In particular the pointwise primal
upper estimate is $O((\log t/t)^\beta)$.
The explicit log specialization of @wirth2025adaptive, Theorem 4.1 displays
$O((\log t)^\alpha\gamma_{t-1}^\beta)$. The rule itself uses $\log(t+1)$ in
@wirth2025adaptive, Eq. (1.3). The theorem above removes the extra factor in that specialization.

**Which harmonic bound is attained.**

For $\gamma_t=\ell/(t+\ell)$, $\ell$ a positive integer, @wirth2023accelerated, Theorem 4.1
bounds the pointwise primal error by
$O(t^{-\ell+\epsilon}+t^{-1/(1-r)}+t^{-2})$ for every $0<\epsilon<\ell$.
Their Proposition 4.3 supplies $r=2\theta/p$ from $p$-uniform convexity and an HEB of
exponent $\theta$ in the intrinsic norm. For the symmetric unit $\ell_p$ ball that
norm equals $\|\cdot\|_p$; finite-dimensional norm equivalence gives the required
smoothness and HEB with changed constants. In particular, for $(p,\theta)=(4,1/2)$,
$\ell=2$, any $0<\epsilon\le 2/3$ gives $O(t^{-4/3})$. More generally, at
$\ell=2$ and $2\theta/p<1/2$, take $\epsilon\le2-\beta$ to get $O(t^{-\beta})$.
At $(p,\theta)=(2,1/2)$, $\ell=2$, the cited weak-growth theorem only gives
$O(t^{-2+\epsilon})$, and the strict reciprocal condition in
[Theorem](#sec-sharp-rates-details-thm-weak-point) is at equality. For $\ell>2$ that critical exponent
$2$ is covered. Each comparison concerns the primal error of the current iterate.
For the canonical log-adaptive example with $p=4,\theta=1/2$, the exact asymptotic
attains [Theorem](#sec-sharp-rates-details-thm-weak-point) with $\beta=4/3$.

**The growth exponents on the planar example.**

For $f(1-u,w)=(2/a)|u|^a+w^2$ on $B_p$, $a\ge2$, strong zero-growth follows
from smoothness and bounded diameter. Positive strong growth fails already along
$w=u^{a-1}$, $u\downarrow0$: the gradient is $2u^{a-1}(-1,1)$, the unique atom is
the fixed point $2^{-1/p}(1,-1)$, and $G\to0$. At $\gamma=1$ the transverse
quadratic term alone gives $D\ge(s_2-w)^2$, bounded away from zero.
For weak growth the exponent $r=2/(ap)$ supplied by Proposition 4.3 is optimal for
this family. To see necessity, take $w=u^{a-1/p}$, a feasible curve for all sufficiently
small $u>0$. The atom is $s=(S,-u^{1/p}S)$ with $S=(1+u)^{-1/p}$.
Then $e\sim(2/a)u^a$, $s_1-x_1=(1-1/p)u+O(u^2)$, and
$G\sim 2(2-1/p)u^a$. At $\gamma=1$,
$D\ge(s_2-w)^2\sim u^{2/p}$. The ratio $D e^{1-r}/G$ is therefore unbounded
for $r>2/(ap)$. Both diagnostic curves concern the global growth conditions,
independently of how an algorithm is initialized. In particular, for the quadratic
boundary target $e_1$ and $p\ge2$ the admissible exponent from
@wirth2023accelerated, Proposition 4.3 is weak $1/p$.
The stronger $2/p$ assertion printed in case 2 of its Example 4.4 fails
for this target, as the two curves demonstrate.

**The critical harmonic endpoint under the geometric assumptions.**

The strict inequality on reciprocal increments can be relaxed when
$G_t\ge\lambda e_t$ for some $\lambda>1$.
For $\ell=\beta=2$ choose $1/\lambda<c<1$.
In the high-error branch of [Theorem](#sec-sharp-rates-details-thm-weak-point),
$e_{t+1}\le(1-c\lambda\gamma_t)e_t\le(1-\gamma_t)e_t$.
Now $(\gamma_{t+1}/\gamma_t)^2=(1+\gamma_t/2)^{-2}\ge1-\gamma_t$
and $\gamma_t/\gamma_{t+1}\le3/2$. The same induction,
with $K\ge(3/2)^2(h+M_0/2)$ and $K\ge e_0/\gamma_0^2$,
gives $e_t=O(t^{-2})$.

(sec-sharp-rates-details-cor-harmonic-critical)=
#### The critical harmonic endpoint

Let $X$ be compact and $2$-uniformly convex in its affine hull.
Assume $f$ is convex, differentiable and smooth over $X$, and satisfies
an HEB with exponent $1/2$. Then canonical harmonic Frank–Wolfe,
$\gamma_t=2/(t+2)$, satisfies $e_t=O(t^{-2})$.

**Proof.**

Work in the affine hull and use the intrinsic norm throughout.
A singleton $X$ is immediate. If all minimizers are stationary, let
$x^*$ be a nearest minimizer to $x$ and $\|x-x^*\|\le\mu\sqrt e$.
For $y=x^*+\tau(x-x^*)$, smoothness gives $e(y)\le B\tau^2 e$
with $B=L\mu^2/2$. Convexity at $x$ and the linear oracle give

$$
G\ge\langle\nabla f(x),x-x^*\rangle
 \ge\frac{1-B\tau^2}{1-\tau}\,e.
$$

Any fixed $0<\tau<\min(1,1/B)$ gives $\lambda>1$.
By @wirth2023accelerated, Propositions 2.8 and 4.3 the strong zero-growth
and weak $r=1/2$ conditions hold, so the preceding argument applies.
This includes globally strongly convex objectives with stationary optimum.

If a minimizer has nonzero gradient, its gradient exposes a proper face
of $X$; every other minimizer must lie in this face by first-order
optimality and convexity. Strict convexity of $X$ makes the face a
singleton. There is a uniform lower bound $m>0$ on the gradient norm even if only
the quadratic smoothness inequality on $X$ is assumed. Write $z$ for
this unique minimizer and $D_X>0$ for the diameter. Choose $v\ne z$
in $X$. The exposing gradient gives $S=\langle\nabla f(z),v-z\rangle>0$.
At $y=z+\tau(v-z)$ with $\tau>0$ sufficiently small, convexity gives
$R(z)>0$, where $R(x)=f(y)-f(x)-(L/2)\|y-x\|^2$, since
$R(z)\ge\tau S-(L/2)\tau^2\|v-z\|^2$. The continuous function
$\max\{e(x),R(x)\}$ is positive throughout the compact set, by
uniqueness at $z$. Convexity at $x$ and the smoothness inequality
to $y$ bound both terms above by $D_X\|\nabla f(x)\|_*$.
Their positive minimum gives the claim.
Writing $s$ for the oracle atom and $\alpha_X$ for the set's curvature
constant, one has $G\ge\alpha_X\|\nabla f(x)\|_*\|x-s\|^2$.
Indeed for $0<\tau<1$ test the oracle at
$(1-\tau)s+\tau x-\alpha_X\tau(1-\tau)\|x-s\|^2 z$,
where $\|z\|=1$ and $\langle\nabla f(x),z\rangle=\|\nabla f(x)\|_*$.
Divide by $\tau$ and pass to zero. Thus smoothness gives
$D\le [L/(2\alpha_X m)]\gamma^2G$, strong growth with exponent one.
The harmonic strong-growth theorem @wirth2023accelerated, Theorem 3.2
with $\ell=2$ now gives the claim.

(sec-sharp-rates-details-open-simple)=
### Canonical open-loop trajectories on the power objective

Fix $p>2$, $a\ge2$, and minimize
$f(1-u,v)=(2/a)|u|^a+v^2$ on the planar unit $\ell_p$ ball.
Use $q=p/(p-1)$, $k=a-2/p$, $s=a-1/p$, and $d=1/(2-q)$.
Two prescribed schedules will be used:

$$
\gamma_t^{\rm H}=2/(t+2),\qquad
 \gamma_t^{\rm L}=\frac{2+\log(t+1)}{t+2+\log(t+1)}.
$$

Each begins with a full FW step.

(sec-sharp-rates-details-thm-open-simple)=
#### Canonical open-loop trajectories

For the quadratic $p=4,\ a=2$, start at $x_0=(0,1/2)$.
The unique two runs satisfy respectively

$$
f(x_t^{\rm H})\sim (3/8)^{2/3}t^{-4/3},\qquad
 f(x_t^{\rm L})\sim 4^{-4/3}(\log(t)/t)^{4/3}.
$$

For each schedule these fixed-start conclusions extend to some relative
neighborhood of $(4,2)$ in $p>2,\ a\ge2$, with the constants
and exponents in [](#eq-sharp-rates-details-open-rate) below. For every $p>2,\ a\ge2$
they hold from a suitable late initial point under the shifted schedule
$\gamma_{T+t}$ for all sufficiently large $T$.

**Scaled dynamics.**

Write $N=2/\gamma_t$, $N^+=2/\gamma_{t+1}$ and $D=N^+-N$.
On the harmonic schedule $D=1$. On the logarithmic schedule
$N=2+2t/(2+\log(t+1))$, so $N\to\infty$, $D\to0$ and
$0\le D\le1/4$ for $t\ge499$. Indeed the derivative of
$2t/(2+\log(t+1))$ is positive and at most $2/(2+\log(t+1))$.
In each case $\sum_t 1/N_t=\infty$. Put

$$
b=N u^k,\quad z=b^d |v|/u^s,\quad
 I=z^q b^{-qd},\quad S=(1+Iu)^{-1/p},\quad
 A=1-(1-S)/u,\quad M=1-2A/N .
$$

Here $u=(b/N)^{1/k}$. The unique linear minimizer has first
coordinate $S$ and transverse coordinate
$-\operatorname{sgn}(v)S u^{1/p}(z b^{-d})^{q-1}$.
The FW update, provided the bracket below is positive, flips the
transverse sign and gives

$$
\begin{aligned}
u^+&=uM,\qquad b^+=b(1+D/N)M^k,\\
 z^+&=(1+D/N)^d M^{kd-s}
     [\,2 z^{q-1} S-(1-2/N)z\,].
\end{aligned}
$$ (eq-sharp-rates-details-open-map)

This identity uses $d(2-q)=1$, which cancels the power of $b$
in the atom term.

Uniformly on compact positive $(b,z)$-rectangles and bounded $D$,
the signed transverse update tends to $H(z)=2z^{q-1}-z$.
Taylor's theorem gives

$$
N(b^+/b-1)=D-2k+\frac{2kz^q}{p b^{qd}}+O(u+1/N).
$$ (eq-sharp-rates-details-open-drift)

Indeed $A=1-I/p+O(u)$. If a compact rectangle traps the run
and $H$ fixes 1 and is a contraction on its transverse interval,
then $z_t\to1$ by the limsup inequality.
Writing $D_\infty=\lim D$, the limiting radial drift is strictly
decreasing in $b$, with unique zero

$$
B=\big[p(1-D_\infty/(2k))\big]^{-1/(qd)} .
$$

Consequently $b_t\to B$ whenever the radial interval contains $B$
in its interior. For any $\epsilon>0$, outside
$(B-\epsilon,B+\epsilon)$ the increment of $b$ eventually
points inward with magnitude at least $c_\epsilon/N$, since $b$
is bounded away from zero. The increments are $O(1/N)=o(1)$, so
the divergent sum forces entry into the interval and every later
excursion has overshoot $o(1)$. Shrinking $\epsilon$ proves the limit.
Since $v^2/u^a=z^2 b^{-2d}u^k\to0$, one obtains the pointwise equivalent

$$
f(x_t)\sim (2/a)(B/N_t)^{a/k}
 \sim\begin{cases}
 (2/a)B^{a/k}\,t^{-a/k},&{\rm H},\\
 (2/a)(B/2)^{a/k}\,(\log(t)/t)^{a/k},&{\rm L}.
 \end{cases}
$$ (eq-sharp-rates-details-open-rate)

**Entry from the canonical first step.**

For $p=4,a=2$ let $c=(|v|/u)^{1/3}$ and $S=(1+c^4)^{-1/4}$.
The original coordinates satisfy

$$
u^+=(1-\gamma)u+\gamma(1-S),\qquad
 v^+=(1-\gamma)v-\gamma\operatorname{sgn}(v)cS .
$$

The accompanying integer certificate encloses this recurrence starting
at $(u,v)=(1,1/2)$, including $\gamma_0=1$. It gives strict rational
inequalities:

$$
\begin{array}{c|r|c|c|c}
 &t&N& b=Nu^{3/2}& z=N^{3/2}\sqrt u\,|v|\\ \hline
 {\rm H}&998&1000&(.6055,.6057)&(.9951,.9953)\\
 {\rm L}&499&(123.4,123.6)&(.4957,.4959)&(.9782,.9784)
\end{array}
$$

Every basic operation rounds both endpoints outward on the grid
$10^{-900}$ or $10^{-260}$, respectively. For a root of degree $j$
with grid denominator $Q$ and endpoint numerator $e$, the integer
root $h$ is accepted only if
$h^j\le eQ^{j-1}<(h+1)^j$. Each use of the transverse sign checks
that its enclosing interval excludes zero. For the log rule the
checker accumulates $\log(t+2)-\log(t+1)$ using
$2\sum_{i\ge0}(2t+3)^{-2i-1}/(2i+1)$. If the first omitted power
is $P=(2t+3)^{2i+1}$, its remaining sum is bounded by $3/P$ by
the geometric series. These finite inequalities and the tail arguments
below have separate verification scopes.

**Harmonic tail.**

Here $k=3/2,\ d=3/2,\ kd-s=1/2$ and $I=z^{4/3}/b^2$.
Use the rectangle $[.50,.75]\times[.90,1.10]$, $N\ge1000$.
We have $u\le.009,\ I\le4.84,\ S>.989,\ -.21\le A\le1$.
On the transverse interval $H(1)=1$, $|H'|<.4$.
In [](#eq-sharp-rates-details-open-map) the bracket differs from $H$ by at most
$2(1.1)^{1/3}(.011)+2(1.1)/1000<.026$, and its positive prefactor
lies between .998 and 1.004. Thus $z^+$ lies strictly inside the interval.
Taylor's formula gives

$$
I/4-5I^2u/32\ \le\ (1-S)/u\ \le\ I/4.
$$

For $b\le.52$, we have $I\ge .85/.52^2$ and hence $A<.25$.
Then $b^+/b\ge(1+1/N)(1-.75/N)>1$ by Bernoulli's inequality.
For $b\ge.70$, $I\le1.16/.70^2$ gives $A>.4$, so
$\log(b^+/b)\le(1-3A)/N<0$. Across the full rectangle
$|b^+-b|<.004$, using $b\le.75$, $-.21\le A\le1$ in
[](#eq-sharp-rates-details-open-map). This proves radial invariance including the middle
band. Here $B=\sqrt{3/8}$.

**Logarithmic tail.**

Use $[.40,.67]\times[.82,1.16]$ and $N\ge120,\ 0\le D\le1/4$.
Since $Iu=(z/b)^{4/3}N^{-2/3}<.172$, $S>.957$;
$I\le1.16^{4/3}/.40^2<8$ gives $|A|\le1$.
On this interval $.936<H(z)<1.072$ and $|H'|<.4$.
The bracket is bounded below by $.936-2(1.16)^{1/3}(.043)$
and above by $1.072+2(1.16)/120$. Bounding the prefactor between
$\sqrt{1-2/120}$ and $\sqrt{1+2/120}(1+1/480)^{3/2}$ yields
$.837<z^+<1.105$.
For $b\le.42$, $I\ge4.3$ and $u\le.024$. The quotient
$[1-(1+Iu)^{-1/4}]/u$ increases with $I$ and decreases with
$u$ by concavity of $x\mapsto1-(1+x)^{-1/4}$. Hence it exceeds
$4.3/4-5(4.3)^2(.024)/32>1$, giving $A<0$ and $b^+>b$.
For $b\ge.64$, $A\ge1-1.22/(4\cdot.64^2)>.25$;
$\log(b^+/b)\le(D-3A)/N<0$. Every radial step has
$|b^+-b|<.019$, from $|A|\le1,\ b\le.67$ in [](#eq-sharp-rates-details-open-map).
These bounds prove invariance. Here $B=1/2$.

**Varying $p,a$.**

The two finite prefixes depend continuously on $(p,a)$ near
$(4,2)$, since all their oracle gradients are nonzero and the
certified sign intervals exclude zero.
The maps on both rectangles extend continuously in $(p,a,1/N,D,b,z)$
to $1/N=0$, with $A=1-I/p$ there. The scaled radial increment
in [](#eq-sharp-rates-details-open-drift) extends jointly there as well, by the
divided difference of $(1+D/N)(1-2A/N)^k$.
The strict transverse bounds, radial step bounds and signs of
the scaled drift on the entire two edge bands hold also at $1/N=0$,
by the inequalities just proved. For instance the limiting lower-band
drift is $1-3A>0$ for the harmonic rule and $D-3A>0$ for the log
rule. Compactness gives the same signs, strict interior entry,
and invariance for all parameters sufficiently close to $(4,2)$.
The limiting transverse derivative stays bounded in magnitude by a
number below one, and $B$ stays in the interior.
Equation [](#eq-sharp-rates-details-open-rate) now gives canonical examples with
genuine Hölder exponents $1/a<1/2$.

For arbitrary $p>2,\ a\ge2$, first choose a small closed positive
interval around $B$. At $z=1$, the limiting expression in
[](#eq-sharp-rates-details-open-drift) has strict inward signs at its two endpoints.
These signs persist on two closed edge bands of positive width and
for $|z-1|\le\delta$ sufficiently small. Since $H'(1)=2q-3\in(-1,1)$,
shrink $\delta$ until $H$ is a strict contraction there.
Uniform convergence gives an invariant transverse interval, positive
bracket and the radial edge signs for all sufficiently late $T$;
$|b^+-b|=O(1/N)$ prevents a jump across either edge band.
Start, for example, with $b=B,\ z=1$ at index $T$. This is
feasible since $u\downarrow0,\ |v|=O(u^s)$ and $sp=ap-1>1$.
This proves the shifted-schedule assertion. It leaves entry from the
specified canonical start on the unmodified power objective outside the
proved neighborhood undetermined. The change of variables uses $q<2$.

(sec-sharp-rates-details-interpolation)=
### Canonical schedules for every curvature and error-bound exponent

A construction by interpolation gives full parameter coverage when the objective
may be chosen for the schedule. It prescribes one alternating orbit and constructs
a convex potential whose ordinary linear oracle realizes every prescribed atom.

(sec-sharp-rates-details-thm-inverse-open)=
#### Inverse construction of a prescribed trajectory

Fix $2\le p<\infty$, $a\ge2$, and choose one of the two schedules

$$
g_t=\frac{\ell}{t+\ell}\quad(\ell>1)
 \qquad\text{or}\qquad
 g_t=\frac{2+\log(t+1)}{t+2+\log(t+1)}.
$$

There exists a separable globally convex objective $f(1-u,v)=\phi(u)+\psi(v)$
on $\mathbb R^2$ with globally Lipschitz gradient and unique minimizer
$(1,0)$. On the unit $\ell_p$ ball its largest Hölder error-bound exponent
is $1/a$. From $x_0=(0,1/2)$, Frank–Wolfe with step $g_t$, including
$g_0=1$, has a unique oracle at every iteration and satisfies

$$
f(x_t)-f^*\ \sim\
 \begin{cases}
 \dfrac{4d^2\ell}{pa(\ell-j)}\,g_t^{\,ja},&\text{harmonic},\\[4pt]
 \dfrac{4d^2}{pa}\,g_t^{\,ja},&\text{logarithmic},
 \end{cases}
 \qquad j=\frac{p}{pa-2},\qquad ja=\frac{p}{p-2/a}.
$$

Here $d>0$ is a sufficiently small constant used in the construction.
The entire trajectory and its objective are independent of the horizon.
For $a=2$ the objective can be chosen globally strongly convex.

**Proof.**

Write $h=1/(pa-2)$, $j=ph\in(0,1]$, and $R=1-(p-2)h=j(a-1)>0$.
For all sufficiently large $t$ prescribe a transverse magnitude
$A_t=d g_t^{1+h}$. To produce $v_t=(-1)^t A_t$ set

$$
s_t=\frac{A_{t+1}+(1-g_t)A_t}{g_t}
     =d g_t^h\left[(g_{t+1}/g_t)^{1+h}+1-g_t\right].
$$

We require $s_t,A_t$ positive and strictly decreasing for the entire run,
$A_0=1/2$, and $s_0<1$. We justify this choice of prefix below.
Define

$$
S_t=(1-s_t^p)^{1/p},\quad \delta_t=1-S_t,\quad
 u_0=1,\quad u_{t+1}=(1-g_t)u_t+g_t\delta_t .
$$

Then $u_1=\delta_0>\delta_1$; induction gives $u_t>\delta_t$ and strict
decrease at every step. The desired atom is $(S_t,-(-1)^t s_t)$.

Here are the tail estimates, including the first-difference bounds needed for
smooth interpolation. Extend $g$ and the displayed tail formulas to real
$x$. Both schedules satisfy

$$
(\log g)'(x)\sim-1/x,\qquad (\log g)''(x)=O(x^{-2}).
$$

For the logarithmic case, put $l=2+\log(x+1)$; then
$(\log g)'=l'/l-(1+l')/(x+l)$, where $l'=1/(x+1)$ and
$l''=-1/(x+1)^2$, giving both estimates. Thus $g(x+1)/g(x)\to1$ and
its logarithmic derivative is $O(x^{-2})$. The bracket defining $s$
tends to two and its derivative is $O(x^{-2}+g(x)/x)=o(1/x)$. It follows
that $s\sim 2d g^h$ and $(\log s)'\sim-h/x$. For
$D=(2d)^p/p$ and $G=(2d)^{2-p}$, use
$\delta=s^p/p+O(s^{2p})$, whose $s$-derivative is
$s^{p-1}(1+O(s^p))$, to obtain

$$
\begin{aligned}
\delta_t&\sim Dg_t^j,& \delta_t-\delta_{t+1}&\sim jDg_t^j/t,\\
 G_t:=2A_t(S_t/s_t)^{p-1}&\sim Gg_t^R,&
 G_t-G_{t+1}&\sim RGg_t^R/t .
\end{aligned}
$$

Indeed $x(\log S)'\to0$ and $x(\log G_x)'\to-R$.
Integration on $[t,t+1]$ gives the stated first differences.

To construct the prefix, first use unscaled amplitudes $A_t/d=g_t^{1+h}$
from some $T\ge3$ onward so that $s_t/d$ is decreasing there. For
$t=T-1,\ldots,2$ choose $A_t/d$ large enough that $A_t>A_{t+1}$
and $s_t>s_{t+1}$; the coefficient of $A_t$ in $s_t$ is positive.
Choose $A_1/d$ large enough also to have
$A_2<(2g_1-1)A_1$, possible since $g_1>1/2$. This ensures
$s_0=A_1>s_1$, and we also impose $s_1>s_2$ and $A_1>A_2$.
All these finite choices are homogeneous in $d$.
Now take $d$ small enough that $A_1<1/2$, and put $A_0=1/2$.
This proves the prefix assertions and ensures $s_t<1$ throughout.

For either schedule there is a constant $U>0$ satisfying

$$
u_t\sim U g_t^j,\qquad u_t-u_{t+1}\sim jU g_t^j/t.
$$

For the harmonic rule set $V_t=u_t/g_t^j$. The multiplier on $V_t$
in the recurrence for $V_{t+1}$ is

$$
(1-g_t)(g_t/g_{t+1})^j=(1-g_t)(1+g_t/\ell)^j
 =1-cg_t+O(g_t^2),\qquad c=1-j/\ell>0.
$$

The additive term is $g_t(D+o(1))$. Subtracting $D/c$, taking
absolute values and iterating (as in the lag argument below) gives
$V_t\to U=D/c=\ell D/(\ell-j)$. The decrement is $g_t(u_t-\delta_t)$,
and $\ell(U-D)=jU$.
For the logarithmic rule $t g_t\to\infty$. The lag $E_t=u_t-\delta_t$
obeys

$$
E_{t+1}=(1-g_t)E_t+\delta_t-\delta_{t+1}.
$$

With $W_t=jDg_t^{j-1}/t$, one has
$W_{t+1}/W_t=1+O(1/t)=1+o(g_t)$. Dividing the lag equation by
$W_{t+1}$ gives a scalar recursion for $E_t/W_t$, with multiplier
$1-g_t(1+o(1))$ and additive term $g_t(1+o(1))$.
The ratio tends to one. Indeed its difference from one, in absolute value,
eventually obeys $e_{t+1}\le(1-g_t/2)e_t+\epsilon g_t$ for any fixed
$\epsilon>0$. Iteration gives $\limsup e_t\le2\epsilon$ since
$\sum_t g_t=\infty$. Therefore $E_t\sim W_t=o(\delta_t)$.
It follows that $U=D$ and $u_t-u_{t+1}=g_t E_t\sim jDg_t^j/t$.

It remains to realize the prescribed atoms with one smooth convex objective.
On the tail choose $P_t=2A_t$ and the above $G_t$.
Choose $N$ so large that $G_t>G_{t+1}>0$ for $t\ge N$.
For $t=N-1,\ldots,0$ choose

$$
P_t>\max\{P_{t+1},\,G_{t+1}(s_t/S_t)^{p-1}\},\qquad
 G_t=P_t(S_t/s_t)^{p-1}.
$$

On $v\ge0$ define $\psi'(v)=2v$ up to $A_N$ and interpolate
linearly through the successive pairs $(A_t,P_t)$ up to $A_0$.
On $u\ge0$ interpolate $\phi'$ linearly through all
$(u_t,G_t)$ and put $\phi'(0)=0$. Continue both derivatives affinely
with slope one above their last knot, integrate with value zero at zero,
and extend both potentials evenly. All segment slopes are positive.
The slopes of $\phi'$ tend asymptotically to

$$
\frac{G_t-G_{t+1}}{u_t-u_{t+1}}
 \sim \frac{RG}{jU}\,g_t^{\,j(a-2)} .
$$

They are bounded throughout. For $a=2$ their infimum is positive.
This proves the asserted global smoothness, convexity and, for $a=2$,
strong convexity. Both derivatives are positive on the positive half-line.
Adjacent $u$-knots and their $G$-values have ratios tending to one.
Monotonicity and squeezing on each interval therefore give

$$
\phi'(u)\sim G U^{1-a}u^{a-1},\qquad
 \phi(u)\sim (G/a) U^{1-a}u^a \quad (u\downarrow0).
$$

These asymptotics and $\psi(v)=v^2$ near zero imply
$f(1-u,v)\ge c(|u|^a+|v|^a)$ near the minimizer with some $c>0$.
On the rest of the compact ball the distance-to-gap ratio for exponent
$1/a$ is bounded by continuity and strict positivity of the gap.
Along $v=0$ every larger error-bound exponent fails.

Finally $\nabla f(x_t)=(-G_t,(-1)^tP_t)$, and
$G_t/P_t=(S_t/s_t)^{p-1}$.
The unique minimizer of its linear form on the strictly convex unit ball is
$(S_t,-(-1)^ts_t)$, by the equality case of Hölder's inequality.
The radial and transverse updates give exactly the prescribed $u_{t+1}$
and $(-1)^{t+1}A_{t+1}$; all iterates are feasible by convexity.
Since $2+2h-ja=1$, one has $A_t^2=o(g_t^{ja})$.
Consequently $f(x_t)\sim (GU/a)g_t^{ja}$. Substitution of the two
values of $U$ and $GD=4d^2/p$ gives the displayed constants. For
$\ell=2$ the harmonic coefficient multiplying $g_t^{ja}$ is $8d^2/[pa(2-j)]$.

The objectives in [Theorem](#sec-sharp-rates-details-thm-inverse-open) may depend on the selected
schedule and on $p,a$. Its all-time oracle realization gives a positive
pointwise asymptotic for each fixed instance. The elementary quadratic
$\ell_4$ example separately compares the two schedules on the same
objective and the same starting point.

(sec-sharp-rates-details-away)=
### What changes with an active set

We use finite convex representations $x=\sum_{a\in S}\alpha_a a$ with positive weights on extreme points. Let $s$ minimize $\langle \nabla f(x),s\rangle$ over the ball, and let $v$ maximize it over $S$. The classical away-step method (AFW) takes the direction with larger negative directional derivative among $s-x$ and $x-v$, with respective caps $1$ and $\alpha_v/(1-\alpha_v)$. On a singleton only the forward direction is used. Pairwise FW (PFW) takes $s-v$ with cap $\alpha_v$. Both maintain the current coefficients by the indicated affine update and remove zero weights. We use exact line search on the resulting capped segment. For the quadratic $f(x)=\|x-e_1\|_2^2$, this is also the capped short step with $L=2$. The statements below allow arbitrary ties. These are the maintained active-set methods of @lacostejulien2015global, with a supplied initial decomposition.

**Matching lower bounds at a prescribed horizon for maintained active sets.**

The initializer is part of the quantified instance. In the following result the geometry, objective, smoothness constant and HEB constant can all be fixed across horizons.

(sec-sharp-rates-details-thm-away-horizon)=
#### The finite-horizon lower bound

Fix $2\le p<\infty,\ a\ge2,\ m=a-2/p$. On the same fixed planar ball $B_p$ and objective $f_a(1-u,w)=(2/a)|u|^a+w^2$, consider either classical maintained AFW or classical maintained PFW. Choose exact line search or the standard short step with any fixed $L\ge L_*$, capped by the usual coefficient limit. There are constants $c>0$ and $T_0$ such that for every integer $T\ge T_0$ there exists an initial point and a supplied decomposition into two boundary atoms for which

$$
f_a(x_T)-f_a(e_1)\ge c\, T^{-a/m}.
$$

The PFW initializer is explicit, apart from the choice of a sufficiently small constant independent of $T$. The AFW initializer can depend on the rule and on $L$. The two initial extreme points may be supplied or obtained by two initialization LMOs in their supporting normal directions. All subsequent steps use only the ordinary FW oracle and the maintained active set.

**Proof.**

Fix a small $h>0$, and set

$$
R=[1-(1-h)^p]^{1/p}\sim p^{1/p}h^{1/p},
 \qquad v_\pm=(1-h,\pm R).
$$

These are the endpoints of the vertical chord at normal deficit $h$. Every point considered initially belongs to the open chord, with its unique positive two-atom weights.

*Pairwise updates.*
Start at $(1-h,0)$, giving each endpoint weight $1/2$. Fix $1<B<p$ and write $E=h^a/R^2=O(h^m)$ and $J=1+2B$. We prove that throughout $0\le t\le 1/(4JE)$ both endpoints have weight at least $1/4$,

$$
3h/4\le u\le h,\qquad |w|\le B(h/R)u^{a-1}.
$$

For any such point put $\eta=|w|/u^{a-1}$. The exact ball atom satisfies

$$
|s_2|\le \eta^{1/(p-1)}\le (Bh/R)^{1/(p-1)}<R
$$

 for small $h$, since $R^p/h\to p>B$. Its first coordinate is positive, and the ball equation gives $s_1>1-h$. Every atom acquired since initialization satisfies these same strict inequalities by induction. The linear functional with coefficients $(-u^{a-1},w)$ therefore has its maximum in the active set at the original chord endpoint with transverse sign $\operatorname{sgn}(w)$, with either endpoint allowed at $w=0$. For $d=s-v$ we obtain

$$
0<d_1\le h,\qquad R\le |d_2|\le2R,\qquad w d_2\le0.
$$

On the feasible transfer segment the derivative of the objective initially equals $-2G$, with $G=u^{a-1}d_1-wd_2>0$, and its second derivative is at least $2d_2^2$ from the transverse quadratic. Thus the exact line-search displacement parameter is at most $G/d_2^2$ whenever that parameter is feasible. The short-step parameter before clipping is $\beta G/\|d\|_2^2$, where $\beta=2/L\le1$. Both candidates are bounded by

$$
G/d_2^2\le J h^a/R^2=J E .
$$

For small $h$, $JE<1/4$, while the available away weight is at least $1/4$ at each induction step. In particular the sufficient exact-root bound is feasible and the cap does not bind. In each update only the selected endpoint can lose weight and its loss is at most $JE$. The decrease in $u$ is at most $hJE$, so after $t$ such steps the endpoint weights are at least $1/2-tJE$ and $u\ge h(1-tJE)$.

For exact line search stationarity at the interior minimizer gives $w^+d_2=(u^+)^{a-1}d_1$, which restores the stated transverse inequality. For short steps put $\lambda=\beta d_2^2/\|d\|_2^2\in[\beta/2,1]$ for small $h$, since $h/R\to0$. Then

$$
w^+=(1-\lambda)w+\lambda u^{a-1}d_1/d_2,\qquad
 |w^+|\le[B-(\beta/2)(B-1)](h/R)u^{a-1}.
$$

For the indicated time range $u^+/u\ge1-(4/3)JE$; hence, by shrinking $h$, $B(u^+/u)^{a-1}\ge B-(\beta/2)(B-1)$. This completes the induction for both rules. In particular $f_a(x_t)\ge(2/a)(3h/4)^a$ throughout this range.

*Away-step updates.*
Choose a sufficiently narrow transverse interval about the fixed ordinate $C$ of the vanilla FW rule under consideration. The tracking proof above supplies for each sufficiently small $h$ a single vanilla orbit from $u_0=h$ with $|y_t-C|\le\delta$ at all times, where $y_t=|w_t|/u_t^{a-1/p}$, and $u_t-u_{t+1}\le K_0u_t^{1+m}$. In the neutral two-step proof both the even and odd strips can be chosen within this interval. Use its initial point on the same chord, with weights $(1\pm w_0/R)/2$. The forward atoms along this orbit have

$$
|s_2|\le (C+\delta)^{q-1}h^{1/p}<R
$$

for small $\delta,h$, since $C<1<p^{1/p}$. Consequently they all lie strictly to the right of the two chord endpoints. If the algorithm has followed forward steps so far, the initial chord weights are still positive because every vanilla step is strictly less than one. The chord endpoint with the sign of $w$ is again the worst active atom.

Normalize both directional gaps by $2u^a$. The away gap is exactly

$$
\frac{h}{u}-1+y\,\frac{R}{u^{1/p}}-y^2u^m .
$$

The forward gap is $A+yD$, in the notation of the exact scaled FW step, and tends uniformly near $C$ to $1+(1-1/p)y^q$ as $u\downarrow0$. The strict margin

$$
C p^{1/p}<1+(1-1/p)C^q
$$

follows from Young's inequality, whose equality condition here would be $C^q=p$. Indeed, at the center $\delta=0$, $h/u=1$, the left and right sides are the limits of the two normalized gaps. By continuity one can first choose $\delta,\epsilon>0$ sufficiently small and then $h$ small, such that the forward gap strictly exceeds the away gap whenever $|y-C|\le\delta$ and $(1-\epsilon)h\le u\le h$. AFW therefore takes precisely the vanilla forward step as long as those conditions hold. The descent bound gives $u_t\ge h-tK_0h^{1+m}$ throughout the common prefix. Induction yields a common prefix through every integer $t\le\epsilon/(K_0 h^m)$, with $f_a(x_t)\ge (2/a)(1-\epsilon)^a h^a$.

In either case the established interval contains $0\le t\le c_0h^{-m}$ for a fixed $c_0>0$ and all sufficiently small $h$. Taking $h=(c_0/(2T))^{1/m}$ gives the assertion.

Thus no uniform bound with a faster exponent and a constant depending only on the fixed geometry, objective and a common initial gap bound holds for these initialized variants. The theorem addresses a prescribed budget even on one fixed planar objective. Its changing initial point and decomposition do not give a fixed-run asymptotic lower bound.

**Upper rate for maintained AFW.**

For exact line search and the fixed-$L$ short step, the preceding AFW lower bound also has a matching upper bound throughout the smooth HEB class. Suppose $K$ is compact and $p$-uniformly convex with curvature constant $\alpha>0$ in the Euclidean convention above, $f$ is convex and $L$-smooth, and $\operatorname{dist}(x,X^*)\le\mu e^\theta$, where $e=f(x)-f^*>0$. Let $g=\nabla f(x)$. For the FW atom $s$ and each $z\in K$,

$$
\langle g,z-s\rangle\ge\alpha\|g\|_2\|z-s\|_2^p.
$$

Indeed, apply optimality of $s$ to the point a distance $\alpha\tau(1-\tau)\|z-s\|_2^p$ in direction $-g/\|g\|_2$ from $s+\tau(z-s)$, divide by $\tau$, and send $\tau\downarrow0$.
Write $G=\langle g,x-s\rangle$ and $A=\langle g,v-x\rangle$, with selected gap $\Delta=\max(G,A)$ for a nonsingleton active set and $\Delta=G$ otherwise. The selected direction $d$ satisfies

$$
\alpha\|g\|_2\|d\|_2^p\le 3\cdot2^{p-1}\Delta .
$$

For forward steps use $z=x$ directly. For away steps, the triangle inequality and the supporting inequality at $z=v,x$ give the right side $2^{p-1}(A+2G)$, and $G\le A$.
Convexity and HEB give $\Delta\ge G\ge e$ and $\|g\|_2\ge e^{1-\theta}/\mu$.

If the trial $\Delta/(L\|d\|_2^2)$ is feasible, smoothness gives a decrease at least $\Delta^2/(2L\|d\|_2^2)\ge c_1 e^{2-2\theta/p}$. An oversize forward trial gives decrease at least $\Delta/2$ from the capped trial $1$. Both estimates hold also for exact line search. The only remaining case is an away cap strictly shorter than the trial. The directional derivative stays negative up to that cap by $L$-smoothness, so either rule actually removes an atom. Over $T$ iterations there can be at most $|S_0|-1$ more such drops than forward additions. Since an addition occurs only on a counted forward iteration, at least $(T-|S_0|+1)/2$ iterations satisfy one of the two descent estimates. Write $\nu=1-2\theta/p>0$. With an initial upper gap bound $H>0$, each counted iteration decreases $e$ by at least $c_2e^{1+\nu}$, for $c_2=\min(c_1,1/(2H^\nu))$. Until termination, convexity of $s\mapsto s^{-\nu}$ then gives $e_{\rm next}^{-\nu}-e^{-\nu}\ge\nu c_2$, and all other iterations are nonincreasing in $e$. Summation yields $e_T=O(T^{-p/(p-2\theta)})$ for a fixed bound on the initial active-set size. This upper argument does not count PFW full transfers, which may replace one atom by another without reducing support size.

**One standard step from the actual slow points.**

Fix $2\le p<\infty$, $q=p/(p-1)$. On the planar ball let $x=(1-u,w)$, with $|w|/u^{2-1/p}\to Y>0$ as $u\downarrow0$, and give the two methods the same radial initial representation. With $\rho=\|x\|_p,\ z=x/\rho,\ \alpha=(1-\rho)/2$, this is $x=(1-\alpha)z+\alpha(-z)$. Then

$$
f(x_{\rm AFW}^+)\sim Y^2u^{4-2/p},
 \qquad f(x_{\rm PFW}^+)\sim \tfrac14Y^{2(q-1)}u^{2+2/p},
 \qquad f(x)\sim u^2 .
$$

This applies at the horizon-independent slow initializers constructed above. The initial representation uses only the input and the ball.

**Proof.**

Write $\sigma=\operatorname{sgn}(w)$. We have $z_2\sim w$ in the sense $z_2/w\to1$, $1-z_1=O(|w|^p)$, and $\alpha\sim u/2$. The FW atom satisfies $1-s_1=O(u)$ and $s_2=-\sigma (Y^{q-1}+o(1))u^{1/p}$ by the exact ball oracle. The unique away atom is $-z$. Its away gap is asymptotic to $4u$, whereas the forward gap is $O(u^2)$. AFW therefore searches on the outward ray from $x$ to $z$. The projection of $e_1$ onto the line through $z$ is $(z_1/\|z\|_2^2)z$. Its coefficient is at most $1$, since $\|z\|_2\ge\|z\|_p=1$, and exceeds $\rho$ by positivity of the away gap. Its squared distance is $z_2^2/\|z\|_2^2$, giving the first asymptotic.

For PFW put $d=s+z$. The full-transfer endpoint is $x+\alpha d=(1-\alpha)z+\alpha s$, whose normal deficit is $O(|w|^p+u^2)$. Its transverse coordinate is asymptotic to $-\sigma Y^{q-1}u^{1+1/p}/2$ when $p>2$, and to $\sigma Y u^{3/2}/2$ when $p=2$. Its squared distance gives an upper bound on the segment minimum. For the matching lower bound, the squared distance to the entire line is $\det(x-e_1,d)^2/\|d\|_2^2$. Here $d_1\to 2,\ d_2=-\sigma(Y^{q-1}+o(1))u^{1/p}$. For $p>2$, the term $-u d_2$ dominates $-w d_1$; for $p=2$, their sum is $-\sigma(Y+o(1))u^{3/2}$. The line and endpoint bounds have identical leading terms.

There is an obstruction to copying a tail consisting solely of the vanilla forward steps into a maintained AFW run. On a quadratic slow orbit the normalized gradient $\nabla f/\|\nabla f\|_2\to-e_1$, $x,s\to e_1$, and the normalized forward gap tends to zero. A retained atom $a\ne e_1$ has normalized away gap tending to $1-a_1>0$. After any finite time the representation of $x\ne e_1$ has such an atom. A forward step of size strictly less than one retains its positive weight, so an infinite forward-only tail would eventually be forced to take an away step. This argument allows intervening away or pairwise steps to have arbitrarily small caps.

**A fixed-instance obstruction for classical short-step variants.**

Let $a>2$, $2\le p<\infty$, and use $f_a(1-u,w)=(2/a)|u|^a+w^2$ on $B_p$, with any fixed valid smoothness bound $L$. Give standard AFW or PFW the extreme atoms $\{\pm e_1\}$ with the unique weights representing $x_0=(1-u_0,0)$. For all sufficiently small positive $u_0$, either method with capped short steps has

$$
f_a(x_t)\sim\frac2a
    \big[(a-2)(2/L)t\big]^{-a/(a-2)} .
$$

Indeed, the gradient is $-2u^{a-1}e_1$, the forward atom is $e_1$, and the away atom is $-e_1$. Every candidate direction is a positive axial vector of length $\ell$; the maximum permitted displacement is $u$. The short-step formula gives displacement $\min(u,(2/L)u^{a-1})$, independently of $\ell$. Taking $(2/L)u_0^{a-2}<1$ keeps both weights positive and gives $u^+=u[1-(2/L)u^{a-2}]$. This sequence decreases to zero. Expanding $(u^+)^{-(a-2)}-u^{-(a-2)}\to(a-2)(2/L)$ and averaging gives the asserted constant. The objective has exact HEB exponent $1/a$. This rules out a general geometric rate, or a general exponent larger than $a/(a-2)$, for the classical short-step variants even in a fixed plane. The exponent leaves a gap to $a/(a-2/p)$; with exact line search this axial run terminates in one step. The construction starts with a specified decomposition, which is available by two ball-oracle calls.

**Geometric convergence with a specified change of representation.**

Consider AFW with radial redecomposition at the beginning of *every* iteration. Before choosing between the usual directions, form the two atoms $\pm z$ above with their radial weights and delete a zero weight. The two extra atoms are available from the exact ball formula or from two additional LMOs in directions $\pm(\operatorname{sgn}(x_i)|x_i|^{p-1})_i$. Thus this variant has a constant oracle cost per iteration. For every fixed $2\le p<\infty$ there is a neighborhood of $e_1$ in which

$$
f(x^+)\le (1-1/128) f(x).
$$

In particular this variant attains a geometric rate on the quadratic instances, including from all their sufficiently small tuned initializers.

**Proof.**

Put $r=\|x-e_1\|_2>0,\ h=(x-e_1)/r,\ k=-h_1=u/r\in[0,1]$. The forward gap divided by $2r$ is
$\langle h,x\rangle+\|h\|_q=-k+r+\|h\|_q\ge1-k$.
Thus it is at least $1/3$ if $k\le2/3$. If $k>2/3$ and $r$ is small, $x$ is interior, since boundary points near $e_1$ have $u=O(|w|^p)$. The gap for moving away from $-z$, divided by $2r$, is
$\langle h,-z-x\rangle=2k+o(1)$ uniformly as $r\to0$, because $x,z\to e_1$ and $\|h\|_2=1$. This gives the same lower bound $1/3$ on the selected normalized decrease $-\langle h,d\rangle$. The direction away from $+z$ cannot win, since $\|x-z\|_2=o(1)$.

For an uncapped step the fractional decrease is $\langle h,d\rangle^2/\|d\|_2^2\ge 1/72$, using $\|d\|_2\le2\sqrt2$. A selected forward step has unconstrained minimizer at most $r/\|d\|_2\le3r<1$. The only remaining case is a capped away step from $-z$, which lands at $z$. Selection gives $2k+o(1)\ge1/3$, hence $k\ge1/8$ after shrinking the neighborhood. Uniformly there, $z_2=w/\rho$, $1-z_1=O(|w|^p)$, and $\rho\to1$, so $f(z)/r^2\le 1-k^2+o(1)\le1-1/128$ for sufficiently small $r$. Every resulting sublevel ball stays in the same neighborhood, proving the iterated estimate.

The one-step result uses a supplied two-atom initialization and ordinary AFW/PFW updates. The geometric bound spends extra ball information at subsequent iterations. For standard maintained AFW and PFW, the single-step result leaves the fixed-dimensional asymptotic question of @halbey2026curvature, Section 4 open. Grimmer and Liu's Theorem 2.1 covers maintained variants with iterates in the LMO history hull under their prescribed initialization and oracle model. In that theorem $x_0=0$, queries are in the span of the observed gradients, iterates and atoms, and iterates lie in the corresponding history hull. Supplying unseen extreme atoms independently at initialization can violate the hull restriction. Its hard family gives a lower bound of order $L\,\mathrm{diam}(S)^2/T^2$ on strongly convex sets in dimension $2(T+1)$; the feasible set, diameter and dimension can depend on the horizon @grimmer2026lower. It gives a different quantifier from a lower asymptotic for one planar run with fixed geometric parameters.

```{include} ../_generated/verification/sharp-frank-wolfe-rates.md
```
