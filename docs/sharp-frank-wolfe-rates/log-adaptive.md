---
title: Log-adaptive steps and weak growth
---

## The exact loss on the quartic quadratic

The log schedule `etaG logStep` from @wirth2025adaptive starts with $\gamma_0=1$. On the same planar $B_4$ quadratic and the same start as the harmonic example,
$$f(x_t)\sim 4^{-4/3}(\log t/t)^{4/3}.$$
The 499-step integer certificate accumulates logarithms using a rational series with a proved tail bound. A second invariant rectangle proves the asymptotic. The [manuscript](proofs.pdf) gives the proof, and the [prefix checker](check_entry.py) reproduces the logarithmic enclosure. The loss of $(\log t)^{4/3}$ on this fixed instance is positive at the level of the leading term.

## Removing the extra logarithmic factor

For a general weak-growth exponent $r$, set $\beta=\min(1/(1-r),2)$. For steps in $(0,1]$ with eventually nonnegative reciprocal increments, if $\limsup_t(\gamma_{t+1}^{-1}-\gamma_t^{-1})<1/\beta$, strong zero-growth and weak $r$-growth give a pointwise $O(\gamma_t^\beta)$ estimate. Above a power threshold the error contracts, and below it the smooth remainder fits the same inductive bound. This removes the additional logarithmic factor in the explicit weak-growth log specialization of Theorem 4.1 of @wirth2025adaptive. The canonical harmonic endpoint $p=2,\theta=1/2$ uses a separate stationary or nonstationary minimizer argument.

```{prf:theorem} Pointwise log-adaptive upper bound
:label: thm-sharp-frank-wolfe-rates-log

Let $0\le r<1$. Under strong zero-growth and weak growth with exponent $r$, the error of the current iterate under the canonical log rule is at most $K\gamma_t^{\min(1/(1-r),2)}$ for some $K>0$ and all $t\ge7$. The two growth constants may differ.
```

```{prf:theorem} The critical harmonic corner
:label: thm-sharp-frank-wolfe-rates-critical

For a compact set uniformly convex of power two, assume convexity, differentiability, the smoothness inequality on the set, a positive smoothness constant, a minimizer and a half-power error bound. Every run with $\gamma_t=2/(t+2)$ satisfies $f(x_t)-f^*\le K/(t+1)^2$ eventually.
```
