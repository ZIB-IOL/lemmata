---
title: Unit-distance colorings of Euclidean three-space
---

```{include} ../_generated/provenance/three-space-coloring.md
```

A proper coloring assigns distinct colors to points exactly one unit apart.
The ordinary chromatic number $\chi$ is the least number of colors among such
colorings. For $\chi_m$ each color class must also be Lebesgue measurable.

```{prf:theorem} Bounds for the ordinary chromatic number
:label: thm-three-space-coloring-ordinary

The unit-distance graph of Euclidean three-space satisfies
$8\le \chi(\mathbb R^3)\le 15$.
```

:::{admonition} Relation to the transfer theorem
:class: tip

Theorem 1.1 and Corollary 1.2 of @koshelev2026ordinary show that the ordinary
and measurable chromatic numbers agree and lie between seven and fifteen. The lower
bound of eight follows from the three-color overlap estimates below.
The transfer theorem lets the same obstruction apply to arbitrary colorings.
:::

## The geometric lower estimate

```{prf:lemma} A planar covering obstruction
:label: lem-three-space-coloring-cover

Let $Q$ be a compact subset of the complex plane containing the open disk of
radius five centered at zero. Every relatively open cover of $Q$ by sets of
diameter at most two covers some point at least three times.
```

```{prf:proof} of [](#lem-three-space-coloring-cover)
:nonumber:

Choose one point in each member of a finite subcover and average them with
a subordinate partition of unity. The resulting map $F$ moves each $x$ by
at most two. Fix $|y|<1$. On $|x|=4$, the straight-line homotopy from $x$
to $F(x)$ avoids $y$, so the image loop winds once around $y$. If $F$
missed $y$ on the disk, that loop would contract in the punctured plane. Hence
the image contains the unit disk. With multiplicity at most two it would
lie in finitely many segments, whose union has zero area.
```

The compact cylinder $D$ has heights in $[0,1]$ and horizontal radius six.
Let $K$ be its closed one-neighborhood. Write $E_r$ for the points where
at least three colors each occupy more than $1/20$ of the ball of radius $r$.

```{prf:theorem} Triple overlap on the quadratic volume scale
:label: thm-three-space-coloring-volume

Suppose seven disjoint Borel sets cover three-space up to a null set and each
avoids unit distance. For all sufficiently large $n$, at $r=1/(n+1)$,
$$
|K\cap E_r|\ \ge\ \frac{|B(0,1)|}{140^3}\,r^2.
$$
```

```{prf:proof} of [](#thm-three-space-coloring-volume)
:nonumber:

A common translation of a unit pair shows that its two ball densities in one
color sum to at most one. For a fixed color, suppose a connected component
above threshold $1/10$ has endpoints more than two apart at arbitrarily small
scales in $D$. Extract a convergent subsequence of the first endpoints. Their
positive densities put positive mass of this color in the fixed radius-$1/4$
ball about the limit. Take a density-one point there. Eventually its distance
to the first endpoint is less than one and to the other endpoint greater than
one. Connectedness gives a point of the component exactly one away. Its
density exceeds $1/10$, so the translated-pair inequality bounds the density
at the fixed point by $9/10$ along radii tending to zero.

On each horizontal radius-five disk the seven densities sum to one. The
connected components above $1/10$, formed inside the open radius-six disk,
cover the smaller disk and eventually have diameter at most two, uniformly in
the height. [](#lem-three-space-coloring-cover) forces three distinct colors
at a common point. Select such a point at each height $j r$, for
$j=0,\ldots,n$. Each ball of radius $r/140$ around these points lies in
$K\cap E_r$, by the Lipschitz bound $7/r$ for ball densities. The heights are
$r$ apart, so the balls are disjoint. Adding their volumes gives the bound.
```

## The analytic upper estimate

Write $g_A(x)$ for the fraction of directions from $x$ whose unit step lands
in $A$. For each color class $A$ we have $0\le g_A\le 1$ and $g_A=0$ on $A$.

```{prf:theorem} Uniform translation estimate
:label: thm-three-space-coloring-translation

For a compact set $K$ and any color class $A$ of the seven Borel cores,
$$
\sup_{\lVert h\rVert\le 2r}\int_K 1_A(x)g_A(x+h)^2\,dx=o(r^2).
$$
```

```{prf:proof} of [](#thm-three-space-coloring-translation)
:nonumber:

Truncate $A$ to the closed two-neighborhood of $K$, obtaining $B$, and put
$g=g_B$. For $x\in K$ and $\lVert h\rVert\le 1$ the forward average is unchanged.
At $x\in A\cap K$, nonnegativity and $g(x)=0$ give
$g(x+h)\le g(x+h)+g(x-h)-2g(x)$. The Fourier multiplier of this second
difference applied to $1_B$ is
$$
2(\cos(2\pi h\cdot\xi)-1)\operatorname{sinc}(2\pi\lVert\xi\rVert).
$$
The sinc formula follows by solving the radial differential equation for the
Fourier transform of normalized surface measure. For $\lVert h\rVert\le 2r$,
the absolute multiplier divided by $r$ is bounded by
$\min(4,4r(2\pi\lVert\xi\rVert)^2)$. This bound tends to zero at each
frequency. Plancherel and dominated convergence prove the estimate uniformly in $h$.
```

```{prf:theorem} Reduction to a quantitative obstruction on the unit sphere
:label: thm-three-space-coloring-reduction

Suppose there is a fixed $\eta>0$ such that whenever seven disjoint Borel
unit-distance-independent classes cover almost every point of the unit sphere,
every three distinct classes have total normalized surface measure at least
$\eta$. Then Euclidean three-space has no Lebesgue-measurable proper seven-coloring.
```

```{prf:proof} of [](#thm-three-space-coloring-reduction)
:nonumber:

Take Borel subsets of full relative measure in the seven color classes.
By Fubini, almost every translated unit sphere meets their omitted set in
surface measure zero. On such a sphere each triple has total mass at least
$\eta$. Averaging over a radius-$r$ ball preserves this inequality at every
center. Write $b_i$ for the resulting average of $g_{A_i}$ and $p_i$ for
the fraction of the ball in $A_i$.

On $E_r$, three $p_i$ exceed $1/20$ and one of the corresponding $b_i$ is
at least $\eta/3$. Hence
$$
\frac{\eta^2}{180}|K\cap E_r|\le \sum_{i=1}^7\int_K p_i b_i^2.
$$
Jensen's inequality bounds $b_i^2$ by the ball average of $g_{A_i}^2$.
In the resulting double average, the shifts $v,w$ for $p_i,b_i$ satisfy
$|w-v|\le 2r$. Changing variables to $y=x+v$ puts the domain inside the
closed one-neighborhood of $K$ when $r\le1$.
[](#thm-three-space-coloring-translation) bounds each shifted integral by
$o(r^2)$ uniformly, so the sum is $o(r^2)$. This contradicts
[](#thm-three-space-coloring-volume) along $r=1/(n+1)$.
```

## The unit-sphere obstruction

On the unit sphere, distance means Euclidean chord length. A random unit
chord has a uniform first endpoint and a uniform second endpoint on its
circle of unit neighbors.

```{prf:lemma} The unit-neighbor angle
:label: lem-three-space-coloring-angle

For $\theta=2\arcsin(1/\sqrt{3})$, we have $\cos\theta=1/3$ and
$\theta/\pi$ is irrational.
```

```{prf:proof} of [](#lem-three-space-coloring-angle)
:nonumber:

The unit neighbors of a point on the sphere form a circle of radius
$\sqrt3/2$. A chord of length one on that circle satisfies
$1=\sqrt3\sin(\theta/2)$, so $\cos\theta=1-2\sin^2(\theta/2)=1/3$.
Niven's theorem restricts rational cosines of rational multiples of $\pi$
to $0,\pm1/2,\pm1$. This excludes $\theta/\pi\in\mathbb Q$.
```

```{prf:theorem} Compactness on the sphere
:label: thm-three-space-coloring-compactness

If four disjoint Borel unit-distance-independent sets cannot cover almost all
of the unit sphere, then the uniform spherical hypothesis of
[](#thm-three-space-coloring-reduction) holds.
```

```{prf:proof} of [](#thm-three-space-coloring-compactness)
:nonumber:

If the bound fails, relabel a sequence of palettes so that the last three
classes have mass tending to zero. Their indicators then tend to zero in
$L^2$. The first four have a common weakly convergent subsequence whose
limits are nonnegative and sum to one almost everywhere.

To pass independence to the limit, consider the second moment of a
neighbor-circle average. It is a correlation with the two-step walk. The height after two steps
has the law of $1/4+(3/4)\cos t$ for a uniform angle $t$, and the longitude
is uniform. This law is absolutely continuous with respect to surface area.
Testing the bounded weak limits against it and applying dominated convergence
gives mean-square convergence of the neighbor averages. Pairing each weak
limit with its strongly convergent neighbor average preserves the zero
monochromatic-edge integral. Nonnegativity then excludes unit chords within
each positive support almost surely.

Select a positive coordinate at almost every point. Average the resulting
four labels over rotations near the identity. Lebesgue differentiation on
the orthogonal group gives a Borel core of full measure in each label.
A common rotation of both endpoints of any fixed unit chord keeps the sum
of its two local fractions for a given label at most one. Two points of the
same density-one core therefore cannot form a unit chord.
```

```{prf:theorem} Uniform spherical exclusion
:label: thm-three-space-coloring-exclusion

There is a positive constant $\eta$ such that in every measurable
seven-coloring of the sphere whose unit chords are proper almost surely,
any three distinct classes have total normalized area at least $\eta$.
```

```{prf:proof} of [](#thm-three-space-coloring-exclusion)
:nonumber:

By [](#thm-three-space-coloring-compactness) it suffices to rule out four
classes. Theorem 1.1 of @malen2014measurable gives the measurable five-color
lower bound at this radius. The Lean proof uses the following rotation
argument. Take density along each latitude by rotating points
through a common angle in $[-r,r]$. Almost every point is a density-one
point of one label. A common rotation preserves the chord joining any fixed
pair, so the two endpoints' fractions in a single label sum to at most one.

Orient the palette so that the latitude at height $1/2$ is covered almost
everywhere. Some label has positive mean $m$. Its rotation through the
unit-chord angle is disjoint from it, so $m\le 1/2$.
Choose a maximum of the periodic primitive of its indicator minus $m$.
At that point every symmetric interval has mean between $m/2$ and
$(1+m)/2$. No label has density one there.

At a mixed point of a covered latitude, at least two labels' fractions fail
to tend to zero. A density-one neighbor cannot have either label. The
two-step walk is absolutely continuous, so almost every first neighbor has
an almost entirely density-one neighbor circle. The height distribution on
a tilted neighbor circle is also absolutely continuous, hence almost every
first neighbor lies on a covered, nonpolar latitude. Either the original
mixed point or one such first neighbor is therefore a mixed center with an
almost entirely density-one neighbor circle. Only two labels can occur
almost everywhere on this circle. A unit step would have to alternate the
two labels, giving each half the circle's measure. Each label is invariant
almost everywhere under the double step. By [](#lem-three-space-coloring-angle)
this rotation is ergodic, so its invariant sets have measure zero or one.
This contradiction gives the bound for disjoint Borel independent classes
covering almost all of the sphere. The density-one cores in
[](#thm-three-space-coloring-compactness) agree almost everywhere with the
classes of any weak measurable coloring, so they preserve all seven masses.
```

```{prf:theorem} Completing a weak spherical coloring
:label: thm-three-space-coloring-completion

Suppose a finite coloring of the sphere is measurable for completed surface
measure, and the endpoints of a uniformly random unit chord have different
colors almost surely. There is an everywhere proper coloring of the sphere
with surface-measurable classes that agrees with the given coloring almost everywhere.
```

```{prf:proof} of [](#thm-three-space-coloring-completion)
:nonumber:

Choose a Borel representative. At almost every point, a random orthogonal
frame conditioned to lie close to the identity preserves its label with
probability tending to one. Prescribe these labels. Given finitely many
vertices, the union bound gives positive probability of meeting all their
prescriptions simultaneously. Every edge among them is proper almost surely
under the same rotation. Compactness of the product of the finite label
sets gives a global coloring meeting every edge constraint and prescription.
As it agrees with the Borel representative almost everywhere, each class is
measurable for completed surface measure.
```

## The bounds in three dimensions

```{prf:theorem} The measurable lower bound
:label: thm-three-space-coloring-eight

Every proper coloring of Euclidean three-space with Lebesgue-measurable
color classes uses at least eight colors.
```

```{prf:proof} of [](#thm-three-space-coloring-eight)
:nonumber:

Take disjoint Borel subsets of full relative measure in the classes of a
hypothetical proper seven-coloring. They cover almost every translated
sphere up to a null set. Label the omitted points arbitrarily. A random
unit chord almost surely avoids them at both ends, so its labels still
differ and all seven masses are preserved. Thus [](#thm-three-space-coloring-exclusion)
gives the uniform $\eta$ required in [](#thm-three-space-coloring-reduction).
The latter forces $|K\cap E_r|/r^2\to0$, contradicting the positive lower
bound along $r=1/(n+1)$.
```

```{prf:proof} of [](#thm-three-space-coloring-ordinary)
:nonumber:

For the lower bound, suppose an arbitrary proper seven-coloring exists.
The three-dimensional transfer theorem produces seven disjoint independent
Borel classes covering almost every point of $\mathbb C\times\mathbb R$.
Identify this space with $\mathbb R^3$ by sending $(z,t)$ to
$(\operatorname{Re}z,\operatorname{Im}z,t)$. This preserves the Euclidean
unit-distance relation and sends null sets to null sets. The transferred
classes satisfy exactly the hypotheses of the incompatible overlap estimates
in [](#thm-three-space-coloring-reduction). The Lean proof uses Henry
Bass's `proper_partition3` for the Borel-set transfer.
[Lean source](https://github.com/outsidetext/euclidean-chromatic-transfer/blob/44cb2c4e48eb679ab971ae4bccee768152d42ba1/lean/OAI/HN3/Density.lean),
[license](LICENSE.txt).

For the upper bound we use the lattice coloring of @radoicic2003note.
Scale a finite set by $\sqrt 5$ and translate it so that it misses the
boundaries of the body-centered cubic lattice cells. Label a cell with
integer center $(a,b,c)$ by $(3a+5b-6c)/2$ modulo $15$. The coordinates
of each center have the same parity. Every point of an open cell lies at
distance less than $\sqrt 5/2$ from its center. If two points at distance $\sqrt 5$ received
the same label, the difference of their centers would have squared norm
less than $20$ and sum of absolute coordinates less than $7$. The center
difference $d$ also has common parity and satisfies
$3d_1+5d_2-6d_3\equiv0\pmod{30}$. Checking the integer triples in
$[-4,4]^3$ under these conditions leaves only $d=0$. Two points in that
one open cell are strictly less than $\sqrt5$ apart. Every finite configuration therefore
admits fifteen colors, and product compactness gives a coloring of all of
three-space.
```

The planar cover proof, the weak compactness lemmas, and the radial differential equation
adapt Apache-licensed Lean code from OpenAI's mathematical library.
[Planar covers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PlaneColoring/PlanarCovers.lean),
[weak compactness](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PlaneColoring/Compactness.lean),
[radial Fourier analysis](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Fourier/Radial),
[license](LICENSE.txt).

```{literalinclude} ../../lean/Lemmata/ThreeSpaceColoring/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/three-space-coloring.md
```
