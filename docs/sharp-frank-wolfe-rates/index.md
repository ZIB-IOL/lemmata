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

The [Frank–Wolfe core](../frank-wolfe-core/index.md) supplies the definitions of an oracle, a run and a Hölder error bound. The [manuscript](proofs.pdf) gives the full proofs and identifies the formal statements behind each result. The [TeX source](proofs.tex), [finite-prefix checker](check_entry.py), [invariant-rectangle checker](check_rectangles.py) and [numerical experiments](check_numerics.py) accompany the entry.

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

The power objective is smooth on the constraint. A matched quadratic continuation outside a fixed normal neighborhood makes $L=a$ the least global smoothness constant for the rescaled objective, and gives both rules the same leading coefficient. At $p=3$ a moving-interval argument in the manuscript gives the common explicit initializer $y_0=C+5Cu_0/24$.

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

For the two concrete rules, the existing uniform-convexity HEB theorem gives its original finite-time bound and burn-in, under its ambient smoothness assumption. The proof passes both rules through the core sufficient-decrease predicate. The manuscript gives an ambient continuation preserving the unmodified power objective on the entire feasible ball.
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

Choose $\gamma_t=\ell/(t+\ell)$ for any $\ell>1$, or choose the canonical log rule below. For every finite $p\ge2$ and $a=1/\theta\ge2$, the manuscript constructs a separable convex objective with globally Lipschitz gradient and exact Hölder exponent $\theta$ on $B_p$. From the fixed start $(0,1/2)$, its unique oracle generates an infinite run with $e_t\sim c\,\gamma_t^\alpha$, $c>0$. The objective can depend on the schedule. Interpolation fixes the derivative at each prescribed iterate so that its gradient exposes the required atom.

On the elementary power objective from the [Hölder section](#sec-sharp-rates-holder), the same canonical start works in a neighborhood of $(p,a)=(4,2)$. For every $p>2$ and $a\ge2$, suitable starts at a sufficiently late schedule index give pointwise equivalents on that objective. The manuscript proves the construction of the knots and the analytic tails. The formal results below give the oracle and the leading constant once the knot hypotheses hold.

```{prf:theorem} Prescribing the oracle by its normal
:label: thm-sharp-frank-wolfe-rates-inverse

If the derivative at each prescribed node is a positive multiple of the inward normal of the chosen unit power-sphere atom, admissible step sizes, initial feasibility and affine updates imply the archive’s Frank–Wolfe run predicate. The proof derives minimization over the entire ball.
```

```{prf:theorem} The leading objective constant from derivative knots
:label: thm-sharp-frank-wolfe-rates-node-rate

For monotone derivative interpolation and sequences satisfying the stated node asymptotics, integration and the tracked normal displacement imply the leading objective constant. The existence of schedules and interpolants satisfying the hypotheses is proved in the manuscript.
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
The explicit log specialization of Theorem 4.1 of @wirth2025adaptive contains an additional factor $(\log t)^{1/(1-r)}$. Above a power threshold the error contracts, and below it the smooth remainder fits the same inductive bound. More generally the manuscript proves $e_t=O(\gamma_t^\beta)$ for steps in $(0,1]$ with $\limsup_t(\gamma_{t+1}^{-1}-\gamma_t^{-1})<1/\beta$. On the quartic quadratic, $r=1/4$ gives $\beta=4/3$, exactly the order attained above.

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

The two initial extreme atoms can be supplied or obtained by two setup oracle calls. The [archive’s away-step and pairwise algorithms](../away-step-frank-wolfe/index.md) specify the weight updates. Their `IsAFWRun` and `IsPFWRun` predicates use a finite global vertex set and a singleton initialization. For the curved two-atom problem, the manuscript specifies the selection rule, cap and coefficient updates and proves the finite-horizon lower bound. The formal results below give the axial recurrence, transfer budget and representation invariant. The lower bound of @grimmer2026lower uses a different oracle model, with span and history-hull restrictions.

```{prf:theorem} Sharp constant for the axial recurrence
:label: thm-sharp-frank-wolfe-rates-axial

For $a>2$, $c>0$ and sufficiently small $u_0>0$, let $u_{t+1}=u_t(1-cu_t^{a-2})$. Then $t^{a/(a-2)}(2/a)u_t^a$ tends to $(2/a)[(a-2)c]^{-a/(a-2)}$. On the two-atom axial example, $c=2/L$ for classical away and pairwise short steps.
```

```{prf:theorem} Summing the weight transferred off the original chord
:label: thm-sharp-frank-wolfe-rates-budget

A uniform per-step transfer budget yields a bound on total mass removed from the original chord up to the prescribed horizon. The selection and geometry estimates giving the per-step bound for the maintained algorithms are in the manuscript.
```

```{prf:theorem} Maintained representations on convex domains
:label: thm-sharp-frank-wolfe-rates-representation

Given a feasible finite representation and an atom minimizing the derivative on the whole convex domain, either of the archive’s maintained short-step updates preserves feasibility and the representation. The archive’s finite-set invariant is applied to the union of the current support with the new atom.
```

```{include} ../_generated/verification/sharp-frank-wolfe-rates.md
```
