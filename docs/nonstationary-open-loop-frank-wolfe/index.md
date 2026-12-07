---
title: Sharp open-loop Frank–Wolfe rates at a nonstationary optimum
numbering:
  headings: false
---

```{include} ../_generated/provenance/nonstationary-open-loop-frank-wolfe.md
```

For the step $2/(t+2)$, plain Frank–Wolfe can have primal error asymptotic to $(\log t)/(2t^2)$ on the planar $\ell_4$ ball. The logarithm comes from averaging the normal displacements of the oracle atoms. The harmonic rate for a strongly convex set was already proved by Wirth, Peña and Pokutta. The refinement here is the exact transition for uniform convexity powers $p>2$, including the logarithm at equality. The [comparison with earlier theorems](#sec-nsfw-literature) gives the scope for both primal and dual gaps.

(sec-nsfw-rates)=
## Rates for the current iterate

Work in the affine hull of a compact convex set $C$, with norm $\|\cdot\|$, dual norm $\|\cdot\|_*$ and closed unit ball $B$. Let $f$ be convex with $L$-Lipschitz gradient on an open convex neighborhood of $C$. Suppose $x^\star$ minimizes $f$ on $C$ and $\nabla f(x^\star)\ne0$, taking the derivative in the affine hull. Our geometric assumption is that for some $\kappa>0$ and finite $p\ge2$, every $v\in C$ satisfies
$$
\tfrac12(x^\star+v)+\kappa\|v-x^\star\|^p B\ \subseteq C.
$$
A uniformly convex set of power $p$ has this property. The usual modulus $\alpha\lambda(1-\lambda)\|u-v\|^p$ gives $\kappa=\alpha/4$. Only chords with one endpoint at $x^\star$ occur in the primal proof.

At $x_t$, let $s_t$ minimize $\langle\nabla f(x_t),s\rangle$ over $s\in C$ and put $x_{t+1}=x_t+\gamma_t(s_t-x_t)$. Write $h_t=f(x_t)-f(x^\star)$ and $P_{i,t}=\prod_{j=i}^{t-1}(1-\gamma_j)$, with $P_{t,t}=1$.

```{prf:theorem} Harmonic and logarithmic steps
:label: thm-nonstationary-open-loop-frank-wolfe-rates

For $\gamma_t=\ell/(t+N)$ with real $N\ge\ell>0$, the following are upper bounds on $h_t$. For $p>2$ put $\beta=p/(p-2)$.

| Geometry | Harmonic numerator | Order of $h_t$ |
| --- | --- | --- |
| $p=2$ | any $\ell$ | $O(t^{-\ell})$ |
| $p>2$ | $\ell<\beta$ | $O(t^{-\ell})$ |
| $p>2$ | $\ell=\beta$ | $O(t^{-\beta}\log t)$ |
| $p>2$ | $\ell>\beta$ | $O(t^{-\beta})$ |

For the canonical log rule $\gamma_t=g_t/(t+g_t)$, $g_t=2+\log(t+1)$, the bound is $O(\gamma_t^\beta)$ for $p>2$, and $O(P_{1,t})$ for $p=2$.
```

The [planar construction](#sec-nsfw-sharp) attains each order from a horizon-independent starting point.

(sec-nsfw-anchor)=
## The one-step estimate

Write $g=\nabla f(x)$, $a=x^\star$, $s=s_t$, $y=x+\gamma(s-x)$ and $d=\|s-a\|$. Centering the smoothness estimate at $x$ while comparing $y$ to $a$ replaces the usual quadratic cost $\|s-x\|^2$ by $d^2$.

```{prf:lemma} Descent relative to a comparator
:label: lem-nonstationary-open-loop-frank-wolfe-anchor

For any comparator $a$ and $0\le\gamma<1$, suppose the smooth convex domain contains $x,a$ and $z=x+\frac{\gamma}{1-\gamma}(s-a)$. Then
$$
\begin{aligned}
 f(y)-f(a)\ \le{}&(1-\gamma)(f(x)-f(a))\\
 &-\gamma\langle g,a-s\rangle\\
 &+\frac{L\gamma^2}{2(1-\gamma)}d^2 .
\end{aligned}
$$
```

```{prf:proof} of [](#lem-nonstationary-open-loop-frank-wolfe-anchor)
:nonumber:

The identity $y=(1-\gamma)z+\gamma a$ gives $f(y)\le(1-\gamma)f(z)+\gamma f(a)$. Apply the quadratic upper model at $x$ to $f(z)$ and substitute $z-x=\gamma(s-a)/(1-\gamma)$. On a compact $C$, the distance from $z$ to $C$ is at most $\gamma\,\mathrm{diam}(C)/(1-\gamma)$, so the argument applies eventually for either schedule.
```

```{prf:lemma} Oracle comparison on a midpoint ball
:label: lem-nonstationary-open-loop-frank-wolfe-midpoint

If $g$ is a linear functional, $s\in C$ satisfies $\langle g,s\rangle\le\min_C\langle g,\cdot\rangle+\delta$, and the ball of radius $R$ about $(a+s)/2$ lies in $C$, then
$$
\langle g,a-s\rangle\ \ge\ 2R\|g\|_*-2\delta .
$$
```

```{prf:proof} of [](#lem-nonstationary-open-loop-frank-wolfe-midpoint)
:nonumber:

The infimum of the functional on the ball is $\langle g,(a+s)/2\rangle-R\|g\|_*$. Compare the oracle value with this number plus $\delta$ and rearrange. This is the midpoint scaling argument of @kerdreux2021projection applied to the current functional and the comparator.
```

At the optimum, apply the same argument with $s=x^\star$, $a=v$ and $g=\nabla f(x^\star)$. First-order optimality and convexity give $f(v)-f(x^\star)\ge2\kappa\|g\|_*\|v-x^\star\|^p$. Thus $x^\star$ is unique. Any zero of the gradient in $C$ would minimize $f$ there, so compactness gives $m=\min_C\|\nabla f\|_*>0$.

```{prf:proof} of [](#thm-nonstationary-open-loop-frank-wolfe-rates)
:nonumber:

Set $c=2\kappa m$ and take a tail with $\gamma\le1/2$. The two lemmas bound the excess over $(1-\gamma)h_t$ by $\gamma(L\gamma d^2-cd^p)$. For $p=2$ it is nonpositive once $L\gamma\le c$. For $p>2$, rescale $d=\gamma^{1/(p-2)}v$. The supremum of $Lv^2-cv^p$ over $v\ge0$ is finite, giving a constant $K$ with
$$
 h_{t+1}\le(1-\gamma_t)h_t+K\gamma_t^{1+\beta}.
$$
For harmonic steps choose $T\ge1$ on this tail. Uniformly for $T\le i\le t$, $P_{i,t}\asymp((i+N)/(t+N))^\ell$, by summing $\log(1-\gamma_j)=-\gamma_j+O(\gamma_j^2)$. With $S_t=\sum_{j=T}^{t-1}(j+N)^{\ell-\beta-1}$, iteration gives
$$
 h_t=O\big((t+N)^{-\ell}(1+S_t)\big).
$$
The sum is bounded, harmonic or polynomial according as $\ell<\beta$, $\ell=\beta$ or $\ell>\beta$.

For the log rule $\gamma_{t+1}^\beta/\gamma_t^\beta=1-O(1/t)=1-o(\gamma_t)$. Hence $A\gamma_t^\beta$ is an upper solution of the recurrence on a tail for sufficiently large $A$. At $p=2$, iteration gives the product directly. Here $\log P_{1,t}=-\tfrac12(\log t)^2-2\log t+O(1)$, by summing $\log(1+g_j/j)$.
```

**Local smoothness.** The proof uses convexity between $z$ and $a$ and one quadratic upper model from $x$ to $z$. For exact oracles it suffices that $f$ be convex and continuously differentiable near $C$ and have Lipschitz gradient near $x^\star$ alone. Indeed, uniform continuity of the gradient on $C$ gives $h_{t+1}\le(1-\gamma_t)h_t+o(\gamma_t)$. Since $\sum_t\gamma_t=\infty$, iteration gives $h_t\to0$. Uniqueness and compactness give $x_t\to x^\star$, and $\|z-x_t\|\to0$. If a gradient lower bound is supplied separately, midpoint thickness along the queried pairs $(x^\star,s_t)$ suffices for the one-step recurrence.

(sec-nsfw-certificates)=
## Dual certificates and smoothness on the set

Let $G_t=\langle\nabla f(x_t),x_t-s_t\rangle$ be the exact Frank–Wolfe gap and let $D_t=f(x_t)-\max_{j\le t}(f(x_j)-G_j)$ be the best stored primal-dual certificate. Then $h_t\le D_t\le G_t$. The assumed midpoint balls anchored at $x^\star$ imply the [affine-invariant strong growth condition](../frank-wolfe-affine-invariant-open-loop/index.md) with smoothness **on $C$**. In fact $h_t\ge c\|x_t-x^\star\|^p$ by optimality, and $K_t=\langle\nabla f(x_t),x^\star-s_t\rangle\ge c\|s_t-x^\star\|^p$ by the oracle comparison. Convexity gives $G_t\ge h_t+K_t$, so $\|x_t-s_t\|^p\le 2^{p-1}G_t/c$. The quadratic model on the feasible segment yields, with $r=2/p$,
$$
 D_{t+1}\le D_t-\gamma_t G_t+A\gamma_t^2 G_t^r.
$$
The stored affine lower bound can only increase, so the same descent estimate holds for $D$ as for $h$.

```{prf:corollary} Log-adaptive dual certificate
:label: cor-nonstationary-open-loop-frank-wolfe-dual

Under strong growth with $0\le r<1$, put $\beta=1/(1-r)$. The canonical log rule gives $D_t=O(\gamma_t^\beta)$, including $\beta>2$.
```

Young’s inequality bounds $A\gamma^2G^r$ by $\eta\gamma G+K_\eta\gamma^{1+\beta}$ for $0<\eta<1$. Since $D_t\le G_t$, the same upper solution proves the corollary. For harmonic $\ell>\beta$, choose $(1-\eta)\ell>\beta$ and apply the product estimate.

For $\ell<\beta$, write $G=D+v$ and use $(D+v)^r\le D^r+v^r$ for $0<r<1$ (the case $r=0$ follows directly). Absorb $A\gamma^2 v^r$ against $\gamma v$. After division by $P_{T,t+1}$, $E_t=D_t/P_{T,t}$ satisfies $E_{t+1}\le E_t+a_tE_t^r+b_t$, where $a_t=O(t^{-2+\ell(1-r)})$ and $b_t=O(t^{-1-\beta+\ell})$. Both are summable. Since $E^r\le1+E$, iteration bounds $E_t$, giving the exact $O(t^{-\ell})$ under strong growth alone. At equality $a_t,b_t=O(1/t)$, so concavity bounds the increments of $(1+E_t)^{1-r}$ from above by $O(1/t)$. This argument yields $O(t^{-\beta}(\log t)^\beta)$ there. For $r=1$, the factors $1-\gamma_t+A\gamma_t^2$ give $D_t=O(P_{T,t})$ because $\sum_t\gamma_t^2<\infty$.

At harmonic equality $\ell=\beta$ use the geometric primal bound. In fact every rate in the table and both log rates also bound the smallest recent $G_j$ and $D_t$ under the theorem’s anchored midpoint and smoothness hypotheses. Sum the primal descent estimate with $\eta=1/2$ over a terminal block $n\le j<t$ with $\sum_{j=n}^{t-1}\gamma_j$ between $1$ and $2$. This bounds $\min G_j$ on the block by $O(h_n+\gamma_n^\beta)$ for $p>2$, and by $O(h_n)$ for $p=2$ after absorption. Harmonic steps have $n\asymp t$. Log steps have $t-n=O(t/\log t)$, so $\gamma_n\asymp\gamma_t$ and $P_{1,n}\asymp P_{1,t}$. Finally $D_t\le h_t+\min_{n\le j<t}G_j$.

(sec-nsfw-errors)=
## Inexact oracles

With a feasible oracle of additive error $\delta_t\ge0$, the midpoint lemma adds $2\gamma_t\delta_t$ to the primal recurrence. Thus the price on a tail is at most
$$
 2\sum_{j=T}^{t-1} P_{j+1,t}\,\gamma_j\delta_j .
$$
For harmonic steps this has order $(t+N)^{-\ell}\sum_{j=T}^{t-1}(j+N)^{\ell-1}\delta_j$ up to constant factors. This weighting is necessary even for an affine objective. On the unit disk take $f(x)=1-x_1$ and $s_t=(1-\delta_t,0)$ with $0\le\delta_t\le2$. Then $h_{t+1}=(1-\gamma_t)h_t+\gamma_t\delta_t$ exactly. In particular, errors $\delta_t\asymp t^{-\ell}$ can contribute $t^{-\ell}\log t$ on their own.

(sec-nsfw-sharp)=
## Sharpness on a planar ball

On the planar unit $\ell_p$ ball use the same objective for every schedule,
$$
 f(x)=1-x_1+\tfrac12x_2^2,\qquad x^\star=(1,0).
$$
Write $u_t=1-x_{t,1}$, $w_t=x_{t,2}$, $q=p/(p-1)$ and $H(w)=(1+|w|^q)^{-1/p}$. The unique atom has coordinates $(H(w),-\operatorname{sgn}(w)|w|^{q-1}H(w))$, by equality in Hölder's inequality. Thus $h_t=u_t+w_t^2/2$ and
$$
\begin{aligned}
u_{t+1}&=(1-\gamma_t)u_t+\gamma_t[1-H(w_t)],\\
w_{t+1}&=(1-\gamma_t)w_t\\
 &\quad-\gamma_t\operatorname{sgn}(w_t)|w_t|^{q-1}H(w_t).
\end{aligned}
$$
For $p=2$ start at $(0,1/2)$. The first atom has first coordinate below one, so $h_t\ge u_t\ge u_1P_{1,t}$ with $u_1>0$. This matches both product bounds, even when the first step is a full step.

### Two schedules from the same point

```{prf:theorem} Critical quartic example
:label: thm-nonstationary-open-loop-frank-wolfe-quartic

On $B_4$, Frank–Wolfe for $f(x)=1-x_1+x_2^2/2$ from $x_0=(0,1/2)$ with $\gamma_t=2/(t+2)$ satisfies
$$
 \lim_{t\to\infty}\frac{t^2 h_t}{\log t}=\frac12 .
$$
```

For the harmonic rule set $g_t=2$, and for the log rule set $g_t=2+\log(t+1)$. In both cases $\gamma_t=g_t/(t+g_t)$. For $t\ge1$ put $\sigma_t=g_t/(2t)$, $a_t=|w_t|/\sigma_t^{3/2}$ and $k_t=(1-\gamma_t)(\sigma_t/\sigma_{t+1})^{3/2}$. Put $H_t(a)=(1+\sigma_t^2 a^{4/3})^{-1/4}$. On $J=[1/32,9/8]$ the sign reverses and the update is
$$
 a_{t+1}=k_t\big[2a_t^{1/3}H_t(a_t)-a_t\big].
$$
To check this from the first step, $a_1=(2/g_1)^{3/2}(1+2^{4/3})^{-1/4}\in J$. Since $g_t$ is nondecreasing and $g_t/t$ decreases, $\sigma_t<3/2$ and
$$
 \tfrac14\le1-\gamma_t\le k_t
 \le\frac{(1+1/t)^{3/2}}{1+2/t}\le1 .
$$
The fourth-root factor is at least $2/3$ on $J$. The concave function $4a^{1/3}/3-a$ is at least $5/24$ at both endpoints. The maximum of $F(a)=2a^{1/3}-a$ over $a\ge0$ is $4\sqrt{2/3}/3<9/8$. Thus the bracket is positive and $J$ is invariant. The maps converge uniformly there to $F$. By concavity and its endpoint values, $F(J)\subset(1/2,9/8)$. All late iterates therefore lie in $[1/2,9/8]$, where $F(1)=1$ and $\sup|F'|<1/2$. The contraction estimate with a vanishing error gives $a_t\to1$.

For harmonic steps $1-H(w_t)\sim1/(4t^2)$. Multiply the normal recurrence by $(t+1)(t+2)$ and sum. The increments are $2(t+1)[1-H(w_t)]\sim1/(2t)$ and $w_t^2=O(t^{-3})$. For the log rule $1-H(w_t)\sim\gamma_t^2/16$, and averaging gives $h_t\sim\gamma_t^2/16$ from the same start.

The certificates have explicit constants too. Exactly $G_t-h_t=w_t^2/2+(1+|w_t|^q)^{1/q}-1$. Hence $G_t\sim D_t\sim h_t$ for the harmonic rule. For the log rule $G_t-h_t\sim3\gamma_t^2/16$. Its historical minimum has the same equivalent because every term is positive and $\gamma_t$ decreases. Since $D_t=h_t+\min_{j\le t}(G_j-h_j)$, both $D_t$ and $G_t$ are asymptotic to $\gamma_t^2/4$.

### Every exponent

For each $p>2$ and each of the two schedules, some fixed start $(0,w_0)$ on this same problem satisfies $|w_t|\sim(\gamma_t/2)^\rho$, where $\rho=(p-1)/(p-2)$. Here is the initialization argument. Put $b=q-1$ and $A_t=|w_t|/(\gamma_t/2)^\rho$. Write $\lambda_t=(\gamma_t/\gamma_{t+1})^\rho$ and $Q_t(A)=H((\gamma_t/2)^\rho A)$. Then
$$
\begin{aligned}
 U_t&=2A_t^bQ_t(A_t)-(1-\gamma_t)A_t,\\
 A_{t+1}&=\lambda_t|U_t|.
\end{aligned}
$$
Since $\gamma_t/\gamma_{t+1}\to1$, the maps converge uniformly near $1$ to $2A^b-A$. Its derivative at $1$ is $2b-1\in(-1,1)$. Choose a small closed interval $[1-\varepsilon,1+\varepsilon]$ where the limiting map is positive and contractive. All sufficiently late maps preserve it, and every orbit entering it tends to $1$ by the contraction estimate with a vanishing additive error.

Such an orbit can start at time zero. At a fixed late time $T$, varying $w_0$ over $[0,1/2]$ gives an interval of attainable $A_T$ containing $[0,d]$ for some $d>0$. Each finite-step magnitude map is continuous, fixes zero and is asymptotic to a positive multiple of $w^b$ at zero. For $0<A\le1-\varepsilon$, the displayed update divided by $A$ is at least $1+\eta$ for some $\eta>0$ uniformly at late times, since $A^{b-1}\ge(1-\varepsilon)^{b-1}>1$. The attainable intervals therefore reach $1-\varepsilon$ in finitely many more steps. A single starting ordinate attaining that value works for the entire infinite tail.

Now $1-H(w_t)\sim d_p\gamma_t^\beta$, $d_p=1/(p2^\beta)$, while $w_t^2=O(\gamma_t^{\beta+1})$. For harmonic steps put $B=d_p\ell^\beta$. Summing the normal recurrence gives $h_t\sim c_0t^{-\ell}$ for $\ell<\beta$ with $c_0>0$, $h_t\sim\ell B\,t^{-\beta}\log t$ for $\ell=\beta$, and $h_t\sim\ell B\,t^{-\beta}/(\ell-\beta)$ for $\ell>\beta$. Indeed $P_{T,t}t^\ell$ has a positive limit, and the summands of $u_t/P_{T,t}$ are asymptotic to a positive constant times $t^{\ell-\beta-1}$. For log steps, $h_t\sim d_p\gamma_t^\beta$. Dividing the normal recurrence by $\gamma_{t+1}^\beta$ gives coefficients $1-\gamma_t+o(\gamma_t)$ and forcing $(d_p+o(1))\gamma_t$ for $u_t/\gamma_t^\beta$. Comparison with $d_p\pm\epsilon$ and $\sum_t\gamma_t=\infty$ yields the limit.

(sec-nsfw-literature)=
## Relation to earlier theorems

- **Fixed harmonic steps.** Remark 3.11 of @wirth2022acceleration proves $O(t^{-\ell/2})$ for even $\ell$ on strongly convex sets. Figure 1 and §7.1.1 plot the *running minimum* of the primal gap for least squares in dimension 100 on $B_2,B_3,B_5$. Proposition 3.6 of @wirth2023accelerated gives strong growth $r=2/p$ from full-set curvature and a gradient lower bound. For the paper's integer $\ell$ and $N=\ell$, Theorem 3.2 already gives $O(t^{-\ell})$ at $p=2$ for both $D_t$ and the smallest FW gap. Theorem 3.4 gives $O(t^{-\ell+\varepsilon}+t^{-\beta})$ for each $\varepsilon>0$, hence the exact supercritical order. Its stated bound leaves slack at and below equality. Theorem 4.1 treats weak growth and the primal gap, with a cap at exponent two.
- **The canonical log rule.** For strong growth the published Theorem 3.4, equation (3.6), of @wirth2026adaptive gives $D_t=O((\log t)^\beta\gamma_t^\beta)$. The certificate estimate above removes the extra $(\log t)^\beta$. [Lemmata 2612.00020](../sharp-frank-wolfe-rates/index.md) already removes the extra factor for the **primal** weak-growth rate capped at two. Thus it covers the present primal log rate when $\beta\le2$. Its quartic quadratic has $\nabla f(x^\star)=0$ and order $t^{-4/3}$ for the same harmonic rule. The linear normal term in the present example changes that order.
- **Other step rules and error bounds.** Theorem 2.2 of @kerdreux2021projection obtains the exponent $\beta$ for $p>2$ with short steps or exact line search. Theorem 4 of @halbey2026curvature gives a stationary quadratic lower bound for those rules. Proposition 3.7 of @pokutta2026frank also uses short steps or line search. Its open-loop Theorems 3.10 and 4.2 give $o(1/t)$ under local dual sharpness and a quantitative rate with a local Hölder error bound for $2/(t+2)$.

The Lean proof builds on the [Frank–Wolfe core](../frank-wolfe-core/index.md), the [affine-invariant gap bounds](../frank-wolfe-affine-invariant-open-loop/index.md) and the [log-adaptive schedule](../frank-wolfe-log-adaptive-open-loop/index.md). The [curvature lower bounds](../frank-wolfe-curvature-lower-bounds/index.md) supply the oracle formula. The [sharp-rates entry](../sharp-frank-wolfe-rates/index.md) supplies the reciprocal-step comparison, first quartic step and radial sum. The five marked statements are kernel-checked. The general matching examples, the other certificate estimates and the accumulated oracle error have proofs above.

```{literalinclude} ../../lean/Lemmata/FWNonstationary/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/nonstationary-open-loop-frank-wolfe.md
```
