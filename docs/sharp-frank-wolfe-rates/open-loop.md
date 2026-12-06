---
title: Canonical harmonic steps
---

Use the harmonic schedule $\gamma_t=2/(t+2)$ and the actual start $x_0=(0,1/2)$. On $B_4$ with $f=(1-x_1)^2+x_2^2$,
$$t^{4/3}f(x_t)\longrightarrow (3/8)^{2/3}.$$
After 998 steps, outward-rounded integer arithmetic places the trajectory strictly inside an invariant rectangle. A contracting transverse map and a scalar radial drift prove the infinite-time limit. This attains the pointwise primal upper rate in Theorem 4.1 via Proposition 4.3 of @wirth2023accelerated. The [manuscript](proofs.pdf) gives the invariant rectangle and the limiting constants. The [prefix checker](check_entry.py) and [rectangle checker](check_rectangles.py) reproduce the finite bounds using exact integer arithmetic.

For any finite $p\ge2$ and $a\ge2$, a separable convex objective with globally Lipschitz gradient can be chosen to realize an entire prescribed orbit from the same start. Its exact HEB exponent is $1/a$. Positive interpolation slopes prescribe the derivative knots, a normal vector exposes the atom, and a scalar tracking estimate fixes the leading coefficient. The resulting objective may depend on the chosen schedule. For the elementary power objective the canonical theorem extends to a parameter neighborhood of $(4,2)$. Shifted starts give pointwise equivalents on that power objective for every $p>2$.

```{prf:theorem} Prescribing the oracle by its normal
:label: thm-sharp-frank-wolfe-rates-inverse

If the derivative at each prescribed node is a positive multiple of the inward normal of the chosen unit power-sphere atom, admissible step sizes, initial feasibility and affine updates imply the archive’s Frank–Wolfe run predicate. The proof derives minimization over the entire ball.
```

```{prf:theorem} A first-step enclosure on the quartic ball
:label: thm-sharp-frank-wolfe-rates-first

At $(u,v)=(1,1/2)$ and $\gamma=1$, the signed quartic recurrence has $u^+\in[0.06,0.10]$ and $v^+\in[-0.75,-0.71]$. Both canonical schedules use this first step. The generic prefix theorem accepts per-step enclosures for any length.
```

```{prf:theorem} The leading objective constant from derivative knots
:label: thm-sharp-frank-wolfe-rates-node-rate

For monotone derivative interpolation and sequences satisfying the stated node asymptotics, integration and the tracked normal displacement imply the leading objective constant. The existence of schedules and interpolants satisfying the hypotheses is proved in the manuscript.
```
