---
title: A transverse discriminant bound for the C19 lattice Green function
---

```{include} ../_generated/provenance/c19-green-slice.md
```

```{prf:theorem} Statement
:label: thm-c19-green-slice

For $|x|,|y|\leq\pi$, set
$$a=\tfrac23(6-\cos x-\cos y-\cos x\cos y),\qquad b=\tfrac23(1+\cos x+\cos y).$$
Then $\sqrt{a^2-b^2}\geq\max(|x|,|y|)/\pi$. In particular the inverse discriminant is controlled away from zero transverse frequency.
```

```{prf:proof} of [](#thm-c19-green-slice)
:nonumber:

The identity $a^2-b^2=(a+b)(a-b)$ gives two estimates. First, $a+b\geq4$. Second, $a-b\geq\tfrac23(2-\cos x-\cos y)$. On the frequency interval, $1-\cos t\geq2(t/\pi)^2$ by the sine bound on the half angle. Applying this estimate separately in each coordinate and taking square roots gives the result.
```

This estimate is used in the lattice Green function construction of @partin2026machine. The original MIT notice is retained in the Lean source. The archive extract is distributed under Apache-2.0. [Tagged source and proof](https://github.com/gpartin/LeanEinsteinDerivation/blob/e30a7ca6ec72e5f1f3bb55879993af4def112fe8/LeanEinstein/Stage2/C19GreenSlices.lean#L145) · [Entry license](./LICENSE.txt).

```{literalinclude} ../../lean/Lemmata/C19GreenSlice/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/c19-green-slice.md
```
