---
title: Sharp Frank–Wolfe rates on uniformly convex balls
---

```{include} ../_generated/provenance/sharp-frank-wolfe-rates.md
```

Halbey, Roux and Pokutta [@halbey2026curvature] proved a fixed-trajectory lower bound for $p\ge3$ and asked how curvature, objective growth and step selection affect the sharp rate. This entry follows the same planar geometry through five questions.

| Part | Result and archive dependency |
| --- | --- |
| [Quadratic lower bound](quadratic.md) | The original asymptotic constant survives in the repelling regime $2<p<3$. The model and one-step recurrence come from [curvature-dependent lower bounds](../frank-wolfe-curvature-lower-bounds/index.md). |
| [Hölder error bounds](holder.md) | Anisotropic growth attains the upper exponent of [Frank–Wolfe over uniformly convex sets](../frank-wolfe-uniformly-convex-sets/index.md) for all finite $p\ge2$ and $0<\theta\le1/2$. |
| [Canonical harmonic steps](open-loop.md) | One infinite run from a specified start attains the fixed-step upper rate. The first step is the full step in [the open-loop definition](../frank-wolfe-open-loop-acceleration/index.md). |
| [Log-adaptive steps](log-adaptive.md) | A new upper estimate uses the [affine-invariant growth predicates](../frank-wolfe-affine-invariant-open-loop/index.md) and the [canonical log schedule](../frank-wolfe-log-adaptive-open-loop/index.md). The same quartic-ball instance measures the exact loss relative to harmonic steps. |
| [Active sets](active-sets.md) | Two-atom initializations obstruct acceleration at a prescribed horizon. The [archive’s away-step and pairwise algorithms](../away-step-frank-wolfe/index.md) specify the weight updates. |

The [Frank–Wolfe core](../frank-wolfe-core/index.md) provides the definitions of an oracle, a run and a Hölder error bound. The [manuscript](proofs.pdf) gives the full proofs and identifies the formal declarations behind each result. The [TeX source](proofs.tex), [finite-prefix checker](check_entry.py), [invariant-rectangle checker](check_rectangles.py) and [numerical experiments](check_numerics.py) accompany the entry.

```{include} ../_generated/verification/sharp-frank-wolfe-rates.md
```
