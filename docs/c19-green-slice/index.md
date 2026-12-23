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

**Context and provenance.** This entry extracts and formalizes an existing
quantitative estimate from Greg Partin’s C19 Green-function development
accompanying @partin2026machine. With the transverse frequencies $x,y$ fixed,
the normalized Fourier symbol of the [C19 stencil](../c19-isotropic-symbol/index.md)
is $a-b\cos z$ in the remaining frequency $z$. The slice Green kernel contains
the factor $1/\sqrt{a^2-b^2}$; off the origin the estimate bounds it by
$\pi/\max(|x|,|y|)$, which is locally integrable in the two transverse dimensions.
The contribution here is a standalone, reusable Lean proof of that estimate,
not a new Green-function construction or a proof of its asymptotics. See the
[original statement and proof](https://github.com/gpartin/C19FieldSectors/blob/e30a7ca6ec72e5f1f3bb55879993af4def112fe8/LeanEinstein/Stage2/C19GreenSlices.lean#L145).
The original MIT notice is retained in the Lean source; the archive extract is
distributed under Apache-2.0 ([entry license](./LICENSE.txt)).

```{literalinclude} ../../lean/Lemmata/C19GreenSlice/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/c19-green-slice.md
```
