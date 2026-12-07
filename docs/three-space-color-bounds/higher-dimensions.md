---
title: Unit-distance colorings in arbitrary dimension
---

Let $S^m(r)$ be the round $m$-sphere of radius $r$ with Euclidean chord distance, and write $S^m=S^m(1)$. Write $\chi_{\mathrm m}$ for the chromatic number with respect to completed surface measure. A coloring must separate **every** pair at distance one. For the spatial results, let $Q=a+[0,1]^d$ and let $D=Q+\overline B(0,1)$ be its closed unit neighborhood.

## Polytope colorings

```{prf:theorem} Spherical polytopes
:label: thm-three-space-color-bounds-spherical-polytopes

For $d\ge3$, a proper coloring of $S^{d-1}$ in which each color class is a countable union of spherical polytopes needs at least $\binom{d+1}{2}$ colors. A spherical polytope here is the radial projection of the convex hull of finitely many unit vectors in a common open hemisphere.
```

```{prf:theorem} Spatial convex pieces
:label: thm-three-space-color-bounds-spatial-convex-dimension

For $d\ge3$, suppose finitely many disjoint Borel unit-distance-independent sets cover $D$. If each is a countable union of convex pieces, each with at most countably many extreme points, then there are at least $\binom{d+2}{2}$ labels.
```

```{prf:corollary} A cube of side three
:label: cor-three-space-color-bounds-polytopal-cube-dimension

For $d\ge3$, a proper coloring of $[0,3]^d$ by countable unions of Euclidean polytopes needs at least $\binom{d+2}{2}$ colors. The same holds for any translate.
```

| Ambient dimension $d$ | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: |
| Spherical polytopes on $S^{d-1}$ | 6 | 10 | 15 | 21 |
| Euclidean polytopes on $[0,3]^d$ | 10 | 15 | 21 | 28 |

```{prf:proof} of [](#thm-three-space-color-bounds-spherical-polytopes) and [](#thm-three-space-color-bounds-spatial-convex-dimension)
:nonumber:

Let $x$ belong to the closure of a color $A$, and let $P\subset A$ be a connected piece. For each $y\in A$, all distances from $y$ to $P$ lie on the same side of one. The two sets of centers obtained by imposing either weak inequality on all of $P$ are closed. Their union therefore contains $x$.

A spatial convex piece on the inside can touch the unit sphere about $x$ only at an extreme point. On the outside it can touch at most once, since the midpoint of two distinct contacts lies strictly inside the ball. Countably many such pieces give countable contact.

For a spherical polytope write $P=\{v/\|v\|:v\in\operatorname{conv} V\}$ and take $x\in S^{d-1}$. On the inside of the cap, every generator has inner product at least $1/2$ with $x$. If the direction of $v$ is a contact, then $1/2\le\langle x,v\rangle=\|v\|/2\le1/2$. Strict convexity forces $v$ to be a generator. On the outside, the normalized midpoint of two distinct contacts would lie in $P$ and have inner product strictly greater than $1/2$ with $x$. Thus a spherical piece also has finite contact. In both settings, countable contact contradicts the positive arc length in [](#thm-three-space-color-bounds-spherical-contact-dimension) and [](#thm-three-space-color-bounds-spatial-contact-dimension).
```

```{prf:proof} of [](#cor-three-space-color-bounds-polytopal-cube-dimension)
:nonumber:

Take $Q=[1,2]^d$. Any point of $D$ differs by at most one in each coordinate from some point of $Q$, so $D\subset[0,3]^d$. A Euclidean polytope is compact and its extreme points are among its finitely many generating vertices. Apply [](#thm-three-space-color-bounds-spatial-convex-dimension).
```

## A circle of common unit neighbors

For $j$ mutually unit-separated vertices in $\mathbb R^d$, subtract their squared-distance equations. Their common unit neighbors form a round $(d-j)$-sphere orthogonal to the affine span of the vertices and centered at their barycenter. Its radius is

$$
r_j=\sqrt{\frac{j+1}{2j}}\qquad(j\ge1).
$$ (eq-three-space-color-bounds-section-radii)

In particular $d-1$ such vertices have a common-neighbor circle. Two points of that circle a unit apart subtend an angle $\theta$ with $\cos\theta=1/d$. For $d\ge3$ the ratio $\theta/\pi$ is irrational. Otherwise $2\cos\theta$ would be a rational algebraic integer strictly between zero and one. A measurable coloring with two labels covering almost all the circle would alternate under rotation by $\theta$. Invariance under the ergodic double step then rules out such a coloring.

```{prf:theorem} Spatial contact with countably many omissions
:label: thm-three-space-color-bounds-spatial-contact-dimension

Let $d\ge3$. Suppose $k<\binom{d+2}{2}$ disjoint Borel unit-distance-independent sets cover $D$ except for at most countably many points. There exist $d-1$ mutually unit-separated vertices $p_1,\ldots,p_{d-1}$ with $p_1\in Q$ and a label $i$ such that a vertex belongs to $\overline{A_i}$ and $A_i$ has positive arc length on their common-neighbor circle.
```

```{prf:theorem} Spherical contact
:label: thm-three-space-color-bounds-spherical-contact-dimension

Let $d\ge3$. If a proper Borel coloring of $S^{d-1}$ has $k<\binom{d+1}{2}$ labels, there are $d-2$ mutually unit-separated points of the sphere and a color $A_i$ whose relative closure contains one of them. The common unit neighbors of those points and the origin form a circle on which $A_i$ has positive arc length.
```

```{prf:lemma} Closures on a round sphere
:label: lem-three-space-color-bounds-round-closures

Let $m\ge1$ and $0<b<\sqrt2$. If finitely many disjoint Borel sets cover almost all of the unit $m$-sphere and each avoids chord length $b$, then $m+1$ distinct color closures meet at some point.
```

```{prf:proof} of [](#lem-three-space-color-bounds-round-closures)
:nonumber:

Average every color indicator under the same small random rotation. The fractions are continuous and sum to one. Fractions of the same color at two points separated by $b$ sum to at most one. For a fixed positive threshold, the component-diameter argument of [](#lem-three-space-color-bounds-component-diameter) works with rotations in place of translations. At sufficiently small scales each component has diameter at most any fixed $a$ with $b<a<\sqrt2$.

Choose a threshold below $1/k$ and a finite cover by these open components. A partition of unity averages one representative from each component. The average at $u$ has positive inner product with $u$ because every active representative is within chord distance $a$ of it. Radial normalization gives a map homotopic to the identity and hence onto. If at most $m$ components met at a point, its image would lie in a finite union of proper linear subspaces. The resulting $m+1$ meeting components have distinct labels. Compactness gives a point in the corresponding closures as the smoothing radius tends to zero.
```

```{prf:proof} of [](#thm-three-space-color-bounds-spatial-contact-dimension) and [](#thm-three-space-color-bounds-spherical-contact-dimension)
:nonumber:

Suppose all endpoint contacts have zero arc length. In space the cube covering lemma, applied to small translation averages on slightly enlarged copies of $Q$, gives a first vertex in $d+1$ color closures. At any subsequent stage rotate a fixed completion of the simplex inside its current sphere of common neighbors. A point of the rotated terminal circle is uniform on that sphere. Fubini's theorem shows that each endpoint color already selected has zero surface measure there. Countably many omitted points also have zero length on every terminal circle.

Discard those labels. The remaining sets cover almost all of the current sphere, where the normalized forbidden chord is $1/r_j<\sqrt2$. By [](#lem-three-space-color-bounds-round-closures), $d-j+1$ fresh closures meet at the next vertex. The spatial construction thus discards $(d+1)+d+\cdots+3$ labels before reaching a circle that needs at least three more. The total is $\binom{d+2}{2}$. The spherical construction starts with the origin as an external center, omits the first $d+1$ labels, and gives $\binom{d+1}{2}$.
```

## From a spatial coloring to a measurable spherical coloring

```{prf:proposition} Restriction to common neighbors
:label: prop-three-space-color-bounds-simplex-restriction

If $\mathbb R^d$ has a proper $k$-coloring, then $S^{d-q}(r_q)$ has a proper $(k-q)$-coloring for each $1\le q\le d$. This holds for arbitrary color classes.
```

```{prf:proof} of [](#prop-three-space-color-bounds-simplex-restriction)
:nonumber:

Choose $q$ vertices of a regular unit simplex. Their labels are distinct. Every common unit neighbor misses all $q$ labels, and these neighbors form the claimed sphere by [](#eq-three-space-color-bounds-section-radii).
```

```{prf:theorem} Deleting the colors at a cube point
:label: thm-three-space-color-bounds-convex-sphere-comparison

Let $d\ge2$ and let the spatial palette on $D$ satisfy the convex-piece hypotheses of [](#thm-three-space-color-bounds-spatial-convex-dimension). From its $k$ labels one obtains an everywhere proper, completed-surface-measurable coloring of $S^{d-1}$ with $k-d-1$ labels. In particular $k\ge d+1+\chi_{\mathrm m}(S^{d-1})$.
```

```{prf:proof} of [](#thm-three-space-color-bounds-convex-sphere-comparison)
:nonumber:

Choose $x\in Q$ in $d+1$ distinct closures by the cube argument above. Each of these colors has countable trace on the unit sphere about $x$. The other colors therefore cover almost all of that sphere. Prescribe their labels on the conull set of rotation-density-one points. For any finite configuration, a sufficiently small random rotation preserves all prescribed labels with positive probability and avoids the uncovered set at all test vertices almost surely. Compactness of the product of the finite label spaces realizes every finite condition at once. The result agrees almost everywhere with the original Borel labels.
```

## The unrestricted argument and its hypotheses

The [companion manuscript](sphere-bounds.pdf) gives a written proof of the following comparisons for arbitrary proper spatial colorings and surface-measurable spherical colorings. Its analytic overlap and smoothing estimates on pages 6–9 await formalization. The Lean propositions below give the numerical deductions with their hypotheses explicit. The [manuscript source](sphere-bounds.tex) accompanies the PDF.

$$
\chi(\mathbb R^d)\ge d+\chi_{\mathrm m}(S^{d-1})\quad(d\ge3),
\qquad
\chi_{\mathrm m}(S^m(r))\ge m+\chi_{\mathrm m}\!\left(S^{m-1}\!\left(\sqrt{1-\frac1{4r^2}}\right)\right)
\quad(m\ge3,\ r>1/\sqrt2).
$$

Averaging over the unit-neighbor sphere gains $(m-1)/2$ Sobolev derivatives in intrinsic dimension $m$. In the manuscript this gives an upper estimate $o(\epsilon^{m-1})$ for the overlap between a color near a point and the same color on its neighbor sphere. Slicing an equatorial band gives a matching lower estimate of order $\epsilon^{m-1}$ if the restricted palette retains too many colors. This is the step that would remove $m$ labels in passing to the smaller sphere.

```{prf:proposition} Iteration of measurable palette reductions
:label: prop-three-space-color-bounds-sphere-iteration

Assume for all $j\ge1$ that $S^2(r_j)$ requires at least five measurable colors. Suppose also that for every $m\ge3$ and $j\ge1$ a measurable $k$-coloring of $S^m(r_j)$ yields a measurable $(k-m)$-coloring of $S^{m-1}(r_{j+1})$. Then every measurable coloring of $S^m(r_j)$ with $m\ge2$ uses at least $\binom{m+1}{2}+2$ colors.
```

```{prf:corollary} The spatial deduction
:label: cor-three-space-color-bounds-spatial-iteration

Under the two hypotheses of [](#prop-three-space-color-bounds-sphere-iteration), suppose also that a given proper $k$-coloring of $\mathbb R^d$, $d\ge3$, yields a measurable $(k-d)$-coloring of $S^{d-1}$. Then $k\ge\binom{d+1}{2}+2$.
```

```{prf:proof} of [](#prop-three-space-color-bounds-sphere-iteration) and [](#cor-three-space-color-bounds-spatial-iteration)
:nonumber:

Apply the section reduction until reaching dimension two. The palette size is at least $5+3+\cdots+m=\binom{m+1}{2}+2$, with the sum after five empty for $m=2$. In space, add $d$ to the spherical bound for $m=d-1$.
```

```{prf:proposition} The four-dimensional deduction
:label: prop-three-space-color-bounds-four-space-conditional

Assume the following three statements.

1. A measurable coloring of $S^2(\sqrt3/2)$ needs at least five colors.
2. A measurable $k$-coloring of $S^3$ yields a measurable $(k-3)$-coloring of $S^2(\sqrt3/2)$.
3. An arbitrary proper $k$-coloring of $\mathbb R^4$ yields a measurable $(k-4)$-coloring of $S^3$.

Then $\chi_{\mathrm m}(S^3)\ge8$ and $\chi(\mathbb R^4)\ge12$.
```

```{prf:proof} of [](#prop-three-space-color-bounds-four-space-conditional)
:nonumber:

The first two hypotheses force $k-3\ge5$ on $S^3$. Applying the third now gives $k-4\ge8$ in $\mathbb R^4$. The five-color input is the irrational-angle case of @malen2014measurable, Theorem 1.1. Here the unit-chord angle on the last circle has cosine $1/4$. The manuscript supplies the written arguments for hypotheses 2 and 3. For comparison, Table 1 of @davies2026measurable gives 11 for unrestricted four-space.
```

## A reusable continuous-vector lemma

```{prf:lemma} Projection from small translates
:label: lem-three-space-color-bounds-local-projection

Let a seminormed additive commutative group act unitarily on a complex Hilbert space, and let $P$ be the orthogonal projection onto the vectors whose orbit is continuous at zero. For every $v$ and every $\epsilon>0$, $Pv$ lies in the closed convex hull of $\{T_a v:\|a\|<\epsilon\}$.
```

```{prf:proof} of [](#lem-three-space-color-bounds-local-projection)
:nonumber:

The closed convex hulls for shrinking balls are nested and contain $v$. Their minimum-norm points converge to a point $w$ in every hull by the parallelogram law. The same law, applied to the midpoint of $w$ and a sufficiently small translate, gives continuity of the orbit of $w$. Against any continuous vector $z$, the pairings $\langle z,T_a v\rangle$ tend to $\langle z,v\rangle$ as $a\to0$. Membership in every hull gives $\langle z,w\rangle=\langle z,v\rangle$, so $w=Pv$.
```

```{prf:corollary} Preserving a zero correlation
:label: cor-three-space-color-bounds-projected-correlation

In the preceding setting let $Y$ be a unitary commuting with every $T_a$. If $\langle v,YT_a v\rangle\to0$ as $a\to0$, then $\langle Pv,YPv\rangle=0$.
```

```{prf:proof} of [](#cor-three-space-color-bounds-projected-correlation)
:nonumber:

Apply [](#lem-three-space-color-bounds-local-projection) to the continuous functional $w\mapsto\langle v,Yw\rangle$. It vanishes at $Pv$. Since $YPv$ is a continuous vector, its pairing with $v-Pv$ is zero as well.
```

```{include} ../_generated/verification/three-space-color-bounds.md
```
