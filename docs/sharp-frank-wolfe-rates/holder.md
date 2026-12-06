---
title: Sharp rates under Hölder error bounds
---

Let $a=1/\theta\ge2$ and minimize $f(1-u,w)=(2/a)|u|^a+w^2$ on the planar unit power ball. With $m=a-2/p$ the limiting ordinate has $C^q=\beta/(2-\beta+\beta/p)$, where $q=p/(p-1)$ and $\beta=1$ for exact line search or $2/L$ for the globally valid short step. The radial decrement is asymptotic to $K u^{1+m}$, with $K=2C^{2-q}(1-C^q/p)$. Summation yields the primal equivalent $(2/a)(mKt)^{-a/m}$. It attains [](#thm-frank-wolfe-uniformly-convex-sets-heb-rate), the published Theorem 2.9 of @kerdreux2020projection.

The original objective is smooth on the constraint. A matched quadratic continuation outside a fixed normal neighborhood makes $L=a$ the least global smoothness constant for the rescaled objective. Both rules then have the same leading coefficient. At $p=3$ a moving-interval proof gives a common explicit initializer $y_0=C+5Cu_0/24$. The analytic estimate for this common seed is a written proof.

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
