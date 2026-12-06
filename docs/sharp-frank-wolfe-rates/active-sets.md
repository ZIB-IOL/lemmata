---
title: Away steps and pairwise transfers
---

The starting state includes both a point and a convex representation. For the usual exact or capped short steps of the maintained away-step and pairwise algorithms, fix the planar power ball, the anisotropic objective and all smoothness and error-bound constants. For every sufficiently large horizon $T$, two initial chord atoms and their weights give error at least $cT^{-p/(p-2\theta)}$. Only the start changes with $T$. Away-step FW also has the matching upper order for bounded initial support, by counting drop steps. The analogous general upper bound for pairwise swaps and a lower asymptotic of the sharp order from one fixed maintained initialization remain open.

The initial extreme atoms can be supplied or obtained by two setup oracle calls. The archive's `IsAFWRun` and `IsPFWRun` use a finite global vertex set and a singleton initialization. Those hypotheses differ from the curved two-atom problem. The manuscript specifies the selection, cap and coefficient updates for this problem. The radial redecomposition result spends up to two extra oracle calls per iteration and has a different rate. The finite-horizon lower of @grimmer2026lower uses a separate span and history-hull oracle model.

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
