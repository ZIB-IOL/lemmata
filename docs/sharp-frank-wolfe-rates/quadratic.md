---
title: The missing quadratic range
---

Write $u=1-x_1$ and $y=|x_2|/u^{2-1/p}$. The upstream formula [](#prop-frank-wolfe-curvature-lower-bounds-one-step) gives the recurrence. At its fixed point $C=(p/(p+1))^{(p-1)/p}$, the limiting transverse derivative is $-2/(p-1)$. For $2\le p<3$ this magnitude exceeds one. A small interval crosses both of its opposite faces under one step. Compactness of the initial ordinates then selects one orbit that stays inside for every time, and backward expansion forces $y_t\to C$.

The reusable theorem `Lemmata.FWSharpRates.strip_orbit` applies to continuous strip maps in either crossing orientation. This argument selects the initializer for the infinite orbit, independently of any requested terminal time. A fixed finite-dimensional extension uses the upstream confinement and explicit objective constant. See [](#thm-frank-wolfe-curvature-lower-bounds-lower-bound) for the complementary $p\ge3$ theorem.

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
