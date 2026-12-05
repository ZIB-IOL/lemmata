---
title: The unit-distance graph of Euclidean three-space requires at least nine colors
---

```{include} ../_generated/provenance/three-space-nine.md
```

The unit-distance graph on $\mathbb R^3$ joins two points when their Euclidean
distance is one. The earlier entry showed that eight colors are necessary
and fifteen suffice. Here we exclude a proper eight-coloring. Together
with the fifteen-color construction in [](#thm-three-space-coloring-ordinary),
this gives

$$
9 \leq \chi(\mathbb R^3) \leq 15.
$$ (eq-three-space-nine-range)

## The chromatic lower bound

Write $\chi$ for the ordinary chromatic number and $\chi_m$ for the chromatic
number when every color class must be Lebesgue measurable. A set is
*independent* if it contains no two points at distance one. On the unit sphere
$S^2$ we use Euclidean chord distance. A *rainbow circle* is a plane section
of $S^2$ that contains a point of every class.

```{prf:theorem} Nine colors are necessary
:label: thm-three-space-nine

Every proper coloring of the unit-distance graph of $\mathbb R^3$ uses at
least nine colors. In particular,

$$
\chi(\mathbb R^3)\geq 9
\qquad\text{and}\qquad
\chi_m(\mathbb R^3)\geq 9.
$$
```

```{prf:proof} of [](#thm-three-space-nine)
:nonumber:

By [](#lem-three-space-nine-borel-reduction), it suffices to exclude eight
disjoint independent Borel sets covering almost all of $\mathbb R^3$.
Such sets would give five disjoint independent Borel sets covering almost
all of $S^2$, with no rainbow circle, by [](#thm-three-space-nine-rainbow-reduction).
Yet [](#thm-three-space-nine-rainbow-circle) gives a rainbow circle for
these same five sets.
```

## Spatial densities and spherical traces

```{prf:lemma} Reduction to a Borel partition
:label: lem-three-space-nine-borel-reduction

Suppose there are no eight pairwise disjoint Borel sets covering almost
every point of Euclidean three-space such that each set avoids distance
one. Then both the ordinary and the measurable unit-distance chromatic
numbers of three-space are at least nine.
```

```{prf:proof} of [](#lem-three-space-nine-borel-reduction)
:nonumber:

A measurable proper eight-coloring gives eight such Borel sets by taking
a Borel subset of full relative measure in each class. An arbitrary proper
eight-coloring gives such sets by the three-dimensional transfer theorem
[@koshelev2026ordinary]. Both possibilities contradict the hypothesis.
```

For the spatial reduction, let $A_1,\ldots,A_8$ be disjoint independent
Borel sets covering almost all of $\mathbb R^3$. Two averages enter the
argument. The first is the volume fraction $p_i^r(x)$ of $A_i$ in the ball
$B(x,r)$. The second is the surface fraction $g_i(x)$ of $A_i$ on the unit
sphere centered at $x$. We let $r$ tend to zero while the sphere keeps
radius one.

```{prf:theorem} Four-color overlap
:label: thm-three-space-nine-fourfold

For such a partition, every compact $K\subset\mathbb R^3$ and every set
$I$ of four labels satisfy
$$
  \int_K \prod_{i\in I} p_i^r(x)\,dx = o(r^2) \qquad (r\downarrow 0).
$$
```

```{prf:proof} of [](#thm-three-space-nine-fourfold)
:nonumber:

There is an $\eta>0$ such that at almost every center some
$i\in I$ has $g_i(x)\ge\eta$. Otherwise we could take a sequence of
proper spherical partitions in which all four masses tend to zero.
A weak $L^2$ limit would be supported on the remaining four colors.
Choosing a positive coordinate gives a weakly proper four-coloring of
the sphere, contradicting the four-color obstruction.

Since all ball fractions lie in $[0,1]$, we have
$\eta^2\prod_{i\in I}p_i^r\le\sum_{i\in I}p_i^r g_i^2$ almost everywhere.
The spherical translation estimate, in the finite-palette form of
[](#thm-three-space-coloring-translation), gives $\int_K p_i^r g_i^2=o(r^2)$
for each label. Summing over the four labels proves the bound.
```

```{prf:theorem} At most three active colors in a direction
:label: thm-three-space-nine-directional

Fix a center $x$ and a countable family of traces from the same spatial
partition. Each trace is a joint weak $L^2$ limit of the eight color
indicators on unit spheres with centers tending to $x$. On each sampled
sphere the classes cover almost every direction. Call a color active at
$u$ if its coordinate is positive in at least one trace. Almost every unit
direction has at most three active colors.
```

```{prf:proof} of [](#thm-three-space-nine-directional)
:nonumber:

For independent uniform directions $u,v$, the sum $u+v$ has a density
with respect to spatial volume. Indeed, its law is rotation invariant
and $\|u+v\|^2=2+2\langle u,v\rangle$ is uniform on $[0,4]$.
Consequently translating a bounded measurable color indicator by centers
tending to $x$ gives convergence in measure under this sum law.

On each approximating sphere, color $i$ at $y+u$ excludes it at
$y+u+v$. Testing the weak limit on pairs with $x+u+v$ of color $i$
shows that the same exclusion holds for every positive trace coordinate,
almost everywhere. We may intersect the conull sets for all chosen traces.
If four colors were active at a typical $u$, the sphere around $x+u$
would then be covered almost everywhere by the remaining four independent
classes. The four-color sphere theorem excludes this.
```

```{prf:theorem} Compatibility of two traces
:label: thm-three-space-nine-traces

Let $T$ and $S$ be traces of the same spatial partition at the same center,
possibly along different sequences of translated spheres. For almost every
ordered unit chord $(u,v)$, no color has both $T_i(u)>0$ and $S_i(v)>0$.
Here the chord law is obtained by applying a uniform orthogonal frame to a
fixed unit chord.
```

```{prf:proof} of [](#thm-three-space-nine-traces)
:nonumber:

Align the polar axis with the displacement of the two sphere centers.
For fixed endpoint heights $s,t$ in $(-1,1)$, the unit-chord equation
determines two opposite longitude differences whenever the intersection is
transverse. On each branch the change of variables adds a height-dependent
shift to the longitude and preserves its uniform measure.

First fix the second sphere and pass to a subsequence of the first along
which the frames converge. The inverse longitude shifts converge on each
regular chart, so every fixed $L^2$ test converges in norm under pullback.
The first color indicator can therefore converge weakly while the second
converges strongly in these coordinates. Their product still vanishes.
Now hold the first trace fixed and pass to the second limit in the same way.
For a random unit chord, the two heights have an absolutely continuous
joint law. The poles and the tangent configurations have measure zero, so
the two branches account for almost every chord.
```

```{prf:theorem} From five groups to a sphere with no rainbow circle
:label: thm-three-space-nine-groups

Fix the spatial partition and a center $x$. Suppose a measurable choice
$c(u)$ of spatial labels satisfies the following conditions.

- The choices on almost every unit chord are disjoint.
- For independent uniform directions $u,v$, the spatial color of
  $x+u+v$ lies outside $c(u)$ almost surely.
- Almost every choice is one of five nonempty groups whose union contains
  all eight labels.

Then five disjoint Borel sets cover almost all of the sphere, each avoids
unit chords, and no plane circle meets all five sets.
```

```{prf:proof} of [](#thm-three-space-nine-groups)
:nonumber:

Assign to each direction the first group equal to its choice. A group
cannot occur at both endpoints of a typical unit chord, since it is
nonempty. For fixed $u+v$, the possible first endpoints lie on the plane
circle perpendicular to $u+v$ through its midpoint. Rotation invariance
makes their longitude uniform. Almost every such circle therefore omits
a group containing the spatial color at $x+u+v$.

To handle exceptional circles, average the indicator of each group over a
common small random rotation. These fractions are continuous in the
starting point. At five marked points on almost every circle, the sum of
the probabilities of missing the respective groups is at least one.
Continuity extends this inequality to every circle, including great
circles. Retain the points where the probability of missing their own
group tends to zero as the rotations shrink. Each group retains full
relative measure, and five such points on one circle would violate the
inequality. Intersecting with the independent Borel representatives gives
the stated sets.
```

## Cover multiplicity and persistent faces

The fourfold overlap bound limits the faces that can persist as $r$ tends
to zero. A covering bound on the cube will force one of the resulting
complexes to contain a sphere map that cannot be filled. We also give the
spherical covering bound used later in [](#thm-three-space-nine-sphere-approximation).

```{prf:theorem} Multiplicity of a cube cover
:label: thm-three-space-nine-cube

Let a finite family of relatively open sets cover $[0,1]^n$. If no member
meets two opposite faces, some point lies in at least $n+1$ members.
```

```{prf:proof} of [](#thm-three-space-nine-cube)
:nonumber:

Assign each member a cube vertex. Its $j$th coordinate is one if the
member meets the face $x_j=1$, and zero otherwise. A subordinate partition
of unity averages these vertices to give a continuous map $F$ preserving
each face. For any interior point $y$, apply the cubical fixed-point theorem
to $x\mapsto x+y-F(x)$ clipped coordinatewise to $[0,1]$. At a fixed point
no coordinate can be on the boundary, by face preservation and
$0<y_j<1$. Thus clipping is inactive there and $F(x)=y$.

If the cover had multiplicity at most $n$, each average would lie in the
affine span of at most $n$ vertices. Finitely many such spans have volume
zero and cannot contain the interior of the cube.
```

```{prf:theorem} Multiplicity of a sphere cover
:label: thm-three-space-nine-sphere-cover

Suppose a finite family of open sets covers the unit two-sphere, and every
pair of points in the same member has chord distance less than $\sqrt 2$.
Then some point lies in at least three members.
```

```{prf:proof} of [](#thm-three-space-nine-sphere-cover)
:nonumber:

Choose a representative in each nonempty member and average the representatives
with a subordinate partition of unity. Every representative with positive
weight at $x$ has positive inner product with $x$. The average therefore
normalizes to a continuous sphere map $F$ with $F(x)\ne -x$.

This map is surjective. If it missed a point, stereographic projection
from that point and Tietze extension would extend $F$ to a sphere-valued
map on all of three-space. The negative of that extension maps the cube
$[-1,1]^3$ into itself. Its Brouwer fixed point would lie on the sphere and
satisfy $F(x)=-x$.

If the cover had multiplicity at most two, every value of $F$ would lie
in the linear span of at most two representatives. Those finitely many
proper subspaces have volume zero. Surjectivity would place all unit
vectors in their union, and hence all of three-space, a contradiction.
```

```{prf:theorem} A persistent complex with a nonextendable sphere map
:label: thm-three-space-nine-persistent

For a hypothetical eight-color partition, call a label set $I$ persistent
at $a$ if, on every closed ball of positive radius about $a$, the integral
of $\prod_{i\in I}p_i^r$ fails to be $o(r^2)$. These sets form a simplicial
complex $K_a$. Its realization consists of the probability vectors whose
positive labels form a persistent face.

At some $a$, a continuous map from the boundary of a three-ball into
$|K_a|$ has no continuous extension over that ball with values in $|K_a|$.
```

```{prf:proof} of [](#thm-three-space-nine-persistent)
:nonumber:

Suppose every such map extends. Cover a cube of side five by finitely many
patches. On each enlarged patch, all faces absent at its center have
product integral $o(r^2)$. Threshold each color fraction at $1/16$, take
its positive part above the threshold, and normalize to get a simplex map.

If all labels of an absent face reach the threshold at a point, the
$7/r$ Lipschitz bound keeps each above half the threshold on a ball of
radius proportional to $r$. Each disjoint ball thus costs at least a
fixed multiple of $r^3$ in the product integral. A maximal separated set
covers the violations with $o(1/r)$ balls. Merge intersecting closed balls
and choose scales so that the sums of radii are summable. The boundary of
each merged ball meeting the cube lies in a single enlarged patch and
avoids every violation there. Fill it in that patch's complex. The modified
map has at most three positive labels everywhere on the cube, by the
four-color overlap bound.

The unit-distance neighbors of a radius-$s$ ball lie in a shell of volume
$O(s)$. Almost every spatial point therefore misses these shells at all
sufficiently late scales. If connected pieces of one positive label
repeatedly spanned distance greater than four, choose starting points just
outside the exceptional balls and take a convergent subsequence. A nearby
density point $z$ of that label can be chosen to miss the shells. Distance
to $z$ crosses one along each connected piece. At the crossing, the original
fraction still exceeds $1/16$, while the fraction at $z$ tends to one.
The sum of these fractions is at most one by exact unit-distance exclusion.

Thus, eventually each connected positive-label set has diameter at most four.
Their components give an open cover of multiplicity at most three, and none
can reach opposite faces of the cube. This contradicts [](#thm-three-space-nine-cube).
```

## The five triangle templates

At a center where a boundary map fails to extend, consider the triangles
of the persistent complex. Removing a triangle along an edge it alone
contains preserves the obstruction. The triangles that survive impose
one of two conditions on the unit sphere.

```{prf:theorem} Two sphere configurations forced by eight spatial colors
:label: thm-three-space-nine-alternatives

Suppose eight disjoint Borel sets cover almost all of three-space and each
avoids distance one. At least one of the following holds on the unit sphere.

1. Five disjoint Borel sets cover almost every point, each avoids unit chords,
   and no plane circle meets all five.
2. There is a measurable assignment of seven labels that sends almost every
   unit chord to an edge of $K_2 \vee C_5$. Its five cycle vertices are
   adjacent in cyclic order, and each of the two remaining vertices is
   adjacent to all six others.
```

```{prf:proof} of [](#thm-three-space-nine-alternatives)
:nonumber:

In the filling argument of [](#thm-three-space-nine-persistent), the cover
of the cube only requires the fillings to have at most three positive labels.
Thus some boundary map fails to extend even into the full two-skeleton of
the simplex on eight labels.

At that center, remove any persistent triangle having an edge in no other
remaining triangle. To retract across this edge, subtract the smaller of
its two endpoint weights from both and add twice that weight at the opposite
vertex. Linear interpolation stays in the two-skeleton. If this removed
all triangles, the image would lie in a graph. Coning each graph edge to
a fixed simplex vertex would fill the boundary map in the two-skeleton.
Hence a nonempty family survives, with each edge in at least two triangles.

Start from one surviving triangle and choose an edge. A second triangle on
that edge must use one of the five remaining labels. The finite certificate
has ten rows. Each row specifies an edge and, for each possible third label,
a permutation exhibiting one of five templates or a configuration from an
earlier row. Thus every surviving family contains a template.

For two templates, the disjointness graph on minimal missing faces of size
at most three is four-colorable. Either would give a measurable four-coloring
of the sphere. The triangular bipyramid and the octahedral boundary each
give five groups covering the eight labels, so [](#thm-three-space-nine-groups)
applies. In the last template the triangles can be labeled $014,015,023$.
Its missing-face states map to $K_2\vee C_5$ preserving disjointness. By
[](#thm-three-space-nine-traces), the measurable choice of states takes
almost every unit chord to a disjoint pair.
```

```{prf:theorem} A monochromatic unit equilateral triangle
:label: thm-three-space-nine-triangle

For any Borel set $A$ on the unit sphere there is a unit equilateral triangle
whose three vertices, after applying a common uniform orthogonal frame, lie
all in $A$ or all in its complement with positive probability.
```

```{prf:proof} of [](#thm-three-space-nine-triangle)
:nonumber:

Suppose every triangle uses both colors almost surely. Let $p_n(x)$ be the
probability that a common random rotation in a shrinking neighborhood of the
identity moves $x$ into $A$. On every unit triangle the sum of the three
probabilities lies in $[1,2]$. Thus at least one vertex has probability
at least $1/3$ and one has probability at most $2/3$. Continuity of $p_n$
and connectedness of the sphere give a point with value in $[1/3,2/3]$.

Move this point to the north pole in each coordinate frame and take a
subsequence on which the frames converge. The original averages converge
almost everywhere to the indicator of $A$. Rotation preserves area and acts
continuously on $L^2$, so along a further subsequence the recentered averages
converge to zero or one at almost every point. Call such a point pure.

If almost every point on a center's unit-neighbor circle is pure, some
unit chord on that circle has two endpoints with the same limit. Otherwise
the two limits would alternate under the irrational angular unit step,
contrary to ergodicity of its double. The triangle sum inequality forces
the center to have the opposite limit. From any starting point a two-step
unit walk has an absolutely continuous endpoint law. Applying this circle
argument twice therefore makes every point pure, including the north pole,
whose averages all lie in $[1/3,2/3]$.
```

```{prf:theorem} Five spherical classes forced by eight spatial classes
:label: thm-three-space-nine-rainbow-reduction

If eight disjoint Borel sets cover almost all of three-space and each avoids
distance one, then five disjoint Borel sets cover almost all of the unit sphere,
each avoids unit chords, and no plane circle meets all five.
```

```{prf:proof} of [](#thm-three-space-nine-rainbow-reduction)
:nonumber:

In the second alternative of [](#thm-three-space-nine-alternatives), color
each point by whether its label belongs to the pentagon or the edge.
Both parts are triangle-free. A positive-measure family of monochromatic
unit triangles from [](#thm-three-space-nine-triangle) contains one for
which all three chords map to edges, a contradiction.
```

## Persistent pairs on the sphere

Now fix five disjoint independent Borel classes covering almost all of
$S^2$. For a point $p$ of the sphere, its unit neighbors form the circle
$\{u\in S^2:\langle p,u\rangle=1/2\}$. How much of each color does this
circle see? If two colors persist as a pair at $p$, we can find poles
arbitrarily near $p$ whose unit-neighbor circles carry zero arclength of
one color and arbitrarily little of the other.

```{prf:theorem} Mean variation of the neighbor-circle average
:label: thm-three-space-nine-pair-energy

Let $\sigma$ be uniform probability on the unit sphere, and let $Tf$ be the
arclength average of $f\in L^2(\sigma)$ on the circle of unit neighbors of
each point. As $h\downarrow0$,
$$
  \iint_{\|y-z\|<h}|Tf(y)-Tf(z)|^2\,d\sigma(y)\,d\sigma(z)=o(h^3).
$$
```

```{prf:proof} of [](#thm-three-space-nine-pair-energy)
:nonumber:

Averaging on a latitude of height $b$ acts on the degree-$l$ component
of the spherical polynomials by the scalar
$\lambda_l(b)=\pi^{-1}\int_0^\pi(b+i\sqrt{1-b^2}\cos t)^l\,dt$.
Indeed, averaging a power of a directional coordinate gives a polynomial
in the same coordinate with this leading coefficient. Self-adjointness
then gives the scalar on the orthogonal complement of lower degrees.
These components span a dense subspace.

For $l\ge1$, the integral gives $|\lambda_l(1/2)|\le\pi/\sqrt l$ and
$|1-\lambda_l(b)|\le l\sqrt{2(1-b)}$. For a uniformly oriented chord of
length $d=\sqrt{2(1-b)}$, the mean squared change of $Tf$ is therefore
at most $2\pi^2 d\|f\|_2^2$. For a polynomial, $Tf$ is Lipschitz and the
mean squared change is $O(d^2)$. Density improves the general bound to
$o(d)$ for each fixed $f$. Conditional on the first endpoint, the other
endpoint lies within distance $h$ with probability $h^2/4$. Integrating
the chord estimate gives the claim.
```

```{prf:corollary} Circles avoiding a persistent pair of colors
:label: cor-three-space-nine-avoiding-frame

In a finite independent Borel partition of almost all of the sphere, call
a pair of labels $i,j$ *persistent at $p$* if in every open ball about $p$
the measure of ordered pairs $(y,z)$ in the ball with colors $i,j$ and
distance below $h$ fails to be $o(h^3)$ as $h\downarrow0$.
For each persistent pair there are centers arbitrarily near $p$ whose
unit-neighbor circle has zero $i$-mass and arbitrarily small $j$-mass.
The parametrizing frames can be chosen in any prescribed conull set.
```

```{prf:proof} of [](#cor-three-space-nine-avoiding-frame)
:nonumber:

Write $g=T1_{A_j}$. A point of color $j$ has no unit neighbor in $A_j$,
so $g(z)=0$ for almost every such point. If almost every $i$-center in
one ball had $j$-mass at least $\eta>0$, each of its ordered $ij$ pairs
would contribute at least $\eta^2$ to the integral in
[](#thm-three-space-nine-pair-energy), up to a null set. The mass of
those pairs would be $o(h^3)$. At any $i$-center the $i$-mass is zero
by independence.
```

## Limiting circles at a pole

Choose a frame in which $p$ is the north pole. Its unit neighbors
have height $1/2$ and horizontal radius $\sqrt{3}/2$. Two such points with
longitude difference $\delta$ have inner product $(1+3\cos\delta)/4$,
so a unit chord changes longitude by $\pm\theta$, where
$\theta=\arccos(1/3)$. An *angular trace* is a joint weak $L^2$ limit of
color indicators on circles whose frames tend to the chosen frame and
whose heights tend to $1/2$. The classes must cover almost every point
of each approximating circle.

```{prf:theorem} Compatibility across two limiting circles
:label: thm-three-space-nine-angular-compatibility

Suppose no unit chord joins classes $i$ and $j$. For any two traces $u,v$
at the same frame and either step $\delta=\pm\arccos(1/3)$,
$v_j(t)u_i(t+\delta)=0$ for almost every longitude $t$.
```

```{prf:proof} of [](#thm-three-space-nine-angular-compatibility)
:nonumber:

The limiting chord equation is $(1+3\cos(s-t))/4=1/2$. Its derivative
in the target angle is nonzero at either solution. Nearby circles
therefore have local branches sending each source angle to the target
of a unit chord. The limiting branch is translation, so the inverse
Lipschitz constants of the nearby branches are locally bounded by two.
This bounds the image densities uniformly. Composition of a fixed
$L^2$ function with these branches then converges strongly, first for
continuous functions and then by density.

Hold one circle fixed and take the weak limit on the other. The exact
chord exclusion passes to this limit by the strong convergence just
proved. Pull the resulting identity back along the reverse branch and
pass to the second weak limit. Finitely many such neighborhoods cover
a period.
```

```{prf:theorem} At most two active angular colors
:label: thm-three-space-nine-angular-size

Fix a partition of almost all of the unit sphere into five independent Borel
classes and a countable family of its angular traces at one frame. For almost
every longitude $t$, at most two labels have positive mass at $t$ in at least
one trace of the family.
```

```{prf:proof} of [](#thm-three-space-nine-angular-size)
:nonumber:

A positive trace coordinate excludes its class at almost every unit
neighbor of that longitude. To pass to the limit, use the height of the
other endpoint and shift its longitude to solve the chord equation.
The shifted endpoint retains the uniform surface law, so its fixed class
indicator converges strongly under the varying parametrizations.
Disintegrating over the initial longitude gives the exclusion on its
neighbor circle. Three active colors would leave two independent
classes covering almost all of that circle. Under the irrational unit
step these two classes would alternate, contradicting ergodicity of
the double step.
```

```{prf:theorem} Persistent triangles are impossible
:label: thm-three-space-nine-angular-triangle

In a partition of almost all of the unit sphere into five independent Borel
classes, the pairs persistent at any one pole form a triangle-free graph.
```

```{prf:theorem} The fifth color at a persistent four-cycle
:label: thm-three-space-nine-angular-square

In a partition of almost all of the unit sphere into five independent Borel
classes, if four colors form a persistent cycle at a pole, some neighborhood
of the pole has zero area in the remaining color.
```

```{prf:proof} of [](#thm-three-space-nine-angular-triangle) and [](#thm-three-space-nine-angular-square)
:nonumber:

For every persistent edge, [](#cor-three-space-nine-avoiding-frame) gives
a trace avoiding both endpoints. A color present in every neighborhood
in positive area also has an avoiding trace, obtained from admissible
circles centered in that color. In both selections one can align the
limiting frames by rotating about their poles.

Take the union of the positive labels across these finitely many witnesses.
At almost every longitude this set has size at most two, escapes each avoided
set, and is disjoint from the set one angular step away. For a persistent
triangle it must contain one of the two remaining colors. Disjointness would
force the two colors to alternate. For a four-cycle $12,23,34,41$, suppose
a trace also avoids color $5$. The only possible sets are then
$13,15,35$ and $24,25,45$, writing $ij$ for a two-element set.
Any two sets within either group intersect. The groups would again
alternate, which the irrational double step excludes.
```

## Pencils of projected lines

Stereographic projection from a point $q$ sends the circles through $q$
to lines. If $q$ has the fifth color and there is no rainbow circle,
every such line misses at least one of the other four colors. To use the
same argument at a point in the essential support of the fifth class, we
first pass to a limit. A pencil is the family of lines through one point
in the projection plane.

```{prf:theorem} Four colors on projected lines
:label: thm-three-space-nine-projected-lines

Assume no plane circle meets all five spherical classes. Project
stereographically from a point in the essential support of the fifth
class. For any random collinear quadruple in the plane whose four
marginals are absolutely continuous with respect to area, the four
points almost surely do not realize the other four prescribed colors.
```

```{prf:proof} of [](#thm-three-space-nine-projected-lines)
:nonumber:

A line lifts to a circle through the pole. The conclusion therefore
holds pointwise when the pole belongs to the fifth class. Approximate
the prescribed frame by frames with poles in that class. Rotations act
continuously on the spherical indicators in $L^2$. Along a common
subsequence, each indicator converges almost everywhere. The
stereographic chart on each bounded disk sends area to a measure
dominated by a multiple of surface area, so the four endpoint laws see
that same convergence. A quadruple realizing all four colors in the
limit would eventually realize them in the approximating frames.
```

```{prf:theorem} A common label in accumulating pencils
:label: thm-three-space-nine-pencil-star

Let five measurable planar sets of finite area cover almost all of a
neighborhood of $p$, and suppose four of them have positive area.
The profile of a line is its set of positive-arclength labels.
Suppose almost every line through $p$ has at most two labels, and the same
holds at each of a sequence of centers $p_n\ne p$ tending to $p$. There
are three distinct profiles $\{c,j\}$, with a common label $c$, each
occurring on a positive-measure set of slopes through $p$. Almost every
line through $p$, and through each sufficiently late $p_n$, has label $c$.
```

```{prf:proof} of [](#thm-three-space-nine-pencil-star)
:nonumber:

Write a line through $p$ as $p+(t,st)$, with slope $s$. The area
element is $|t|\,dt\,ds$. Translation continuity lets each recurring
two-label profile at $p$ persist on positive measure along a subsequence
of the nearby centers. Also, every recurring profile at $p$ meets almost
every nearby pencil profile. To see this, take a bounded positive-measure
family of slopes with the given profile. Removing a short interval of
near-parallel slopes leaves positive measure, and the remaining lines
intersect the nearby line inside the covered neighborhood. For almost
every pair of slopes the intersection point supplies a common label.
For either pencil the signed displacement to the intersection is an
invertible fractional linear function of the other slope away from the
baseline and parallel directions, so exceptional null sets are preserved.

Thus every recurring pair at $p$ meets every recurring profile there,
and a set of at most two labels meets them all. Choose a recurring profile
for each of four distinct labels. A label outside the hitting set belongs
to a two-label profile, since its partner must lie in the hitting set.
A label outside this first pair gives a second pair meeting it at a label
$c$. The two pairs use only three labels. A fourth label has a profile
meeting both pairs, so its partner must be $c$. These three pairs have
distinct leaves. Any set of size at most two meeting them all contains $c$.
```

```{prf:theorem} Three non-negligible interactions at an accumulation of pencils
:label: thm-three-space-nine-pencil-isolation

In an open convex planar window of finite area, let five measurable classes
cover the window up to a null set, with at least four of positive area.
Assume the two-label pencil hypothesis of [](#thm-three-space-nine-pencil-star).
There is a label $c$ with at least three other labels $j$ for which the
area of ordered $j,c$ pairs at distance less than $h$ is not $o(h^3)$.
```

```{prf:proof} of [](#thm-three-space-nine-pencil-isolation)
:nonumber:

Take the center $c$ and three leaves from [](#thm-three-space-nine-pencil-star).
Suppose a leaf $j$ has pair interaction $o(h^3)$. At either of two distinct
pencil centers, any line carrying $j$ uses only $c,j$ almost surely.
In slope and displacement coordinates, restrict to slopes of density at least
one half at every sufficiently small mesh scale. These restrictions exhaust
almost every slope carrying $j$. A change of label over a radial step $h$
can be compared through a set of intermediate points of area at least $h^2$.
Each intermediate point yields a cross-label pair within distance $3h$.
The area of starting points with a change is therefore $o(h)$ on buffered
coordinate rectangles away from the pole. Summing along an equal mesh
makes the indicator invariant under fixed radial shifts, and Fubini gives
constancy on almost every half-ray.

Density-one membership is consequently invariant under positive dilations
about both centers inside the window. Away from their joining line, two
successive dilations reach an entire neighborhood, since the two directions
are linearly independent. Membership is thus constant on each open half
of the window. The positive area of $j$ forces one half to have label $j$
almost everywhere. Almost every line through the limiting center then
carries $j$, contradicting the occurrence of a different star edge.
```

## From persistent pairs to a four-cycle

At each point of the sphere, form the graph on the five labels whose edges
are the persistent pairs. The pencil argument rules out accumulation of
points where this graph contains a cycle. The spherical covering bound
then forces a four-cycle at one of the remaining points.

```{prf:theorem} Finitely many cyclic centers
:label: thm-three-space-nine-cycle-finiteness

If no circle meets all five classes, the persistent graph is a forest
outside a finite set of sphere points.
```

```{prf:proof} of [](#thm-three-space-nine-cycle-finiteness)
:nonumber:

All five classes have positive area. Dropping a null class would leave
four independent Borel classes covering almost every direction, which the
spherical obstruction in the proof of [](#thm-three-space-coloring-exclusion)
rules out.

A simple cycle has three to five vertices. Triangles are excluded by
[](#thm-three-space-nine-angular-triangle), so a permutation of the labels
puts every cycle in square or pentagon order. If infinitely many points
carry cycles, compactness and the finite
number of labelings give a convergent sequence with a common labeled
cycle. Every edge persists at the limit since persistence is closed.
By [](#thm-three-space-nine-angular-triangle), a pentagon has no chord.
At a square the fifth label is absent near the limit by
[](#thm-three-space-nine-angular-square), and neither diagonal can occur.

For a square, project from a support point of the fifth class. For a
pentagon, project from a different center in the sequence, where every
class has support. In a small disk around the limit, every missing edge
has negligible planar interaction. The projected line exclusion and the
support of four active classes give the two-label pencil hypothesis
there. Now [](#thm-three-space-nine-pencil-isolation) gives three
distinct persistent edges at one vertex of the limiting graph, whereas
each vertex on its cycle has degree two.
```

```{prf:theorem} Spherical packing for a missing edge
:label: thm-three-space-nine-sphere-packing

Suppose the ordered close-pair mass of two classes in a spherical ball of
radius $R$ is $o(h^3)$. Fix a positive threshold. In the concentric
half-radius ball, points where both rotation fractions reach the threshold
are covered by caps whose total radii tend to zero.
```

```{prf:proof} of [](#thm-three-space-nine-sphere-packing)
:nonumber:

A rotation carrying $x$ to $y$ can be chosen at operator distance at most
$|x-y|$ from the identity. Right translation by such a rotation and Haar
averaging over a chord cap bound the rotation fraction by a fixed multiple
of the area fraction in that cap. The constant is uniform because balls in
the frame group have a uniform doubling bound, obtained by rescaling in
the finite-dimensional space of operators. Each bad point therefore
contributes at least a constant times $h^4$ to the pair mass at scale $3h$.
A maximal $2h$-separated set has disjoint $h$-caps, so its cardinality is
$o(1/h)$ and its $3h$-caps cover all bad points.
```

```{prf:theorem} Obstruction to approximation by graphs
:label: thm-three-space-nine-sphere-approximation

Fix a threshold between zero and $1/5$. The threshold maps of five
independent spherical classes cannot agree with continuous maps to the
one-skeleton outside disjoint exceptional caps at scales tending to zero
if the sum of all exceptional radii over the scales is finite.
```

```{prf:proof} of [](#thm-three-space-nine-sphere-approximation)
:nonumber:

A cap of chord radius $s<1/2$ has all its unit neighbors in a shell of
area $2s$. Almost every point therefore eventually avoids the exceptional
unit neighbors. If a positive-coordinate component had diameter exceeding
$1+\eta$ infinitely often, move one endpoint to the boundary of its
exceptional cap when necessary. These endpoints move a vanishing distance
and converge along a subsequence to a support point of that color. Choose
a typical point $z$ of the color sufficiently close to the limit. Its
rotation fraction tends to one, and connectedness gives a point of the
component at distance one from $z$. This point lies outside the exceptional
caps and has rotation fraction above the threshold. Independence bounds
the two fractions by one in sum, a contradiction. For small $\eta$ the
components thus have diameter below $\sqrt{2}$, contrary to
[](#thm-three-space-nine-sphere-cover) since at most two labels overlap.
```

```{prf:theorem} Four spherical continua
:label: thm-three-space-nine-square-continua

If no circle meets all five classes, there are a point $p$, a radius
$a>0$, and a labeling of the persistent square at $p$ with the following
property. For each edge $ij$ there is a compact connected set $K_{ij}$
containing $p$ and a point at chord distance at least $a$ from $p$.
If some points of $K_{ij}$ are closer than one to $z$ and others are
farther than one, then $z$ lies outside the essential supports of both
endpoint classes.
```

```{prf:proof} of [](#thm-three-space-nine-square-continua)
:nonumber:

Remove shrinking disjoint caps around the finitely many cyclic centers.
On the compact complement, the packing estimate gives exceptional caps
of arbitrarily small total radius. Each exceptional boundary lies in
one forest patch and can be filled in a spanning tree. If every removed
cap could also be filled in the one-skeleton, the resulting global map
would contradict [](#thm-three-space-nine-sphere-approximation).
After taking a subsequence one center has an unfillable inner boundary
at every scale. Choose an outer boundary in a fixed band about that
center. Each exceptional cap excludes at most its diameter in radial
levels, so this boundary can avoid all exceptional caps.

On each annulus consider the edges whose midpoint fibers contain a
compact connected set meeting both boundaries. If these edges formed a
forest, separating the remaining midpoint fibers and contracting a
spanning tree would allow the inner boundary to be filled. Thus the
crossing edges contain a cycle. Their outer endpoints show that its edges
belong to the center's persistent graph. A pentagonal outer loop must hit
every vertex, since a loop missing a vertex contracts after reducing its
weight to zero. At each of these five points one color has rotation
fraction at least $1-4\alpha$. The five points are concyclic, so every
common rotation misses at least one of the proposed colors. Taking
$\alpha=1/40$ gives a contradiction.

The remaining cycle is a square. Take a Hausdorff limit of the crossing
continua for each edge along a subsequence with the same labels.
Connectedness passes to the limit. The shrinking inner radius and fixed
outer band give the two distance claims. At almost every point strictly
straddled by the limit, all late crossing continua meet its unit sphere
outside the exceptional caps. At these neighbors both endpoint fractions
exceed the threshold. Independence therefore keeps both fractions at the
straddled point below $1-\alpha$. Neither class can have positive area
in the open straddling set, by differentiation.
```

## Angular restrictions at the square

Label the square vertices $0,1,2,3$ in cyclic order and the fifth color $4$.
On the circle of unit neighbors of the center, two directions separated by
$\theta=\arccos(1/3)$ are a unit distance apart. The diagonal states
$U$ and $V$ have palettes $\{0,2\}$ and $\{1,3\}$ respectively. Write $X$
for a palette containing $4$. The essential support of a state consists of the
directions in whose every neighborhood it has positive arclength.

```{prf:theorem} Angular states at a persistent square
:label: thm-three-space-nine-diagonal-states

A five-class sphere partition with no rainbow circle gives a persistent square
with three angular states $U,V,X$. Each has positive arclength and almost
every direction has a different state from its $\theta$-translate.
There are four tangent directions, one per edge. The signs of their dot
products with the azimuth at almost every $U$ direction are $(+,-,-,+)$ or
the reverse of all four signs. For $V$ the patterns are $(+,+,-,-)$ and its
reverse. The essential support of $U$ has positive distance from the antipode
of the essential support of $V$.
```

```{prf:proof} of [](#thm-three-space-nine-diagonal-states)
:nonumber:

Choose one angular trace avoiding each persistent edge and two more traces
from latitudes approaching the circle from opposite sides. Their joint palette
has at most two labels and escapes all four edges. This leaves precisely the
two diagonals or a palette containing $4$. Disjoint palettes at step $\theta$
give distinct states. Omitting any state almost everywhere would force a
measurable two-state alternation at this step, which is impossible.

Each continuum in [](#thm-three-space-nine-square-continua) has a limiting
unit secant at the center. A nonzero dot product with this tangent places a
nearby secant endpoint on one side of the unit sphere about the circle point.
A small half-neighborhood on the opposite side of the central latitude is
therefore straddled by the continuum and excludes its two endpoint labels.
At a diagonal direction each of the two one-sided traces must retain a
diagonal label. Applying this to the four edges gives the stated signs.

For almost every pair of directions in opposite diagonal states, the second
common unit neighbor must have color $4$. Indeed its height, as a function
of the angular separation $s$, is $4/(5+3\cos s)-1$. This gives an absolutely
continuous height distribution, so the two angular trace exclusions apply.
Continuity puts the common neighbor of any pair of essential-support
directions in the support of color $4$. For antipodal directions this
neighbor is the center, where $4$ is absent in measure. Compactness gives
the positive separation.
```

```{prf:theorem} Exclusion at angular contact
:label: thm-three-space-nine-diagonal-contact

Consider the square and traces above. Suppose one direction realizes all
four signs of a diagonal pattern and a direction one angular step away
realizes at least three specified signs of either orientation of that same
diagonal. The two directions cannot both belong to its essential support.
```

```{prf:proof} of [](#thm-three-space-nine-diagonal-contact)
:nonumber:

The three signs at the second direction exclude three colors on one side,
leaving a diagonal label $i$ and color $4$. The full pattern at the first
direction also supplies a side with this pair. In two open patches using
only $i,4$ almost everywhere, a unit edge forces opposite locally full
colors at its endpoints. To see local fullness, take a two-step unit walk
starting near one endpoint, crossing to the other patch and returning.
Its final point has the starting color. The endpoint law is absolutely
continuous in surface area. Taking starting frames from the essential
support of either color passes this conclusion to the limiting frame.
If both colors were supported there, a positive set of walks would end
in both classes.

Nearby unit chords are parametrized by the two endpoint heights and the
first longitude. Restricting the heights to their chosen sides and the
longitude to a small connected arc gives a connected family. The two
opposite color assignments are disjoint open alternatives, so the assignment
is constant. On the side assigned color $4$, the one-sided trace includes
$4$ almost everywhere on a neighborhood of the original direction. This
excludes that direction from the essential support of the diagonal.
```

### Unit chords between diagonal sectors

Choose an angular origin. Call an open interval
*pure* for a diagonal if that diagonal occurs almost everywhere on it.
Write $D,E$ for the two diagonals, in either order, and
$\theta=\arccos(1/3)$ for the angular unit step.

```{prf:proposition} Three one-sided pure intervals
:label: prop-three-space-nine-one-sided-chords

For every $\varepsilon>0$, purity for $D$ on $(0,\varepsilon)$ and
$(\theta-\varepsilon,\theta)$ excludes purity for $E$ on
$(2\theta,2\theta+\varepsilon)$.
```

```{prf:proof} of [](#prop-three-space-nine-one-sided-chords)
:nonumber:

Write $F(a,b)$ for the second common unit neighbor of the circle points
at angles $a,b$. At transverse directions in opposite pure intervals,
$F(a,b)$ has a neighborhood of full measure for color $4$. Indeed, both
incident directions vary continuously with the common neighbor, and the two
trace exclusions together rule out all four diagonal labels almost everywhere
on that neighborhood. Two such locally full points cannot be a unit apart.

Put $q(x)=(5+3\cos x)/4$. The squared distance from $F(a,b)$ to $F(a,d)$
equals one exactly when
$$G(a,b,d)=\tfrac32(1-\cos(d-b))-q(a-b)q(a-d)=0.$$
At $(2\theta,0,\theta)$ this expression vanishes. For small $e>0$,
increasing $b$ alone makes it negative, while increasing $a$ alone makes it
positive, by strict decrease of cosine on $(0,\pi)$. Along
$(a,b,d)=(2\theta+et,e(1-t),\theta-et(1-t))$ these are the two
endpoint signs. An interior zero puts the three directions in the stated
pure intervals and gives the forbidden unit distance.
```

```{prf:proposition} Pure intervals in the exact-cross case
:label: prop-three-space-nine-cross-chords

Let $\theta<\alpha<\pi-\theta$. Purity for $D$ on $(0,\alpha-\theta)$
excludes simultaneous purity for $E$ on $(\alpha,\pi-\theta)$ and
$(2\theta,\alpha+\theta)$.
```

```{prf:proof} of [](#prop-three-space-nine-cross-chords)
:nonumber:

Fix $0<u<\alpha-\theta$ and vary $(b,d)$ along the segment from
$(\alpha,\alpha+\theta)$ to $(\pi-\theta,2\theta)$. At the first
endpoint the chord numerator is one. Writing $c=\cos(\theta/2)$ and
$y=\cos(\alpha+\theta/2-u)$, sixteen times the denominator minus sixteen
equals $9(y+c/3)(y+3c)<0$, since $y<\cos(3\theta/2)=-c/3$ and $c>1/2$.
At the other endpoint the numerator is $2/9$, while the denominator equals
$2/3$ at $u=0$ and increases up to the chosen $u$. Thus $G(u,b,d)$ changes
sign. Its interior zero gives two locally full points of color $4$ at unit
distance as in [](#prop-three-space-nine-one-sided-chords).
```

```{prf:proposition} Width of a diagonal sector
:label: prop-three-space-nine-short-layout

Under the square-trace hypotheses of [](#thm-three-space-nine-diagonal-states),
choose either diagonal $D$ and call the other $E$. There are angular
coordinates on a half-turn in which the allowed sectors for $D,E$ are
$(0,l)$ and $(s,e)$, with $0<l<s<e\leq\pi$ and $l<\theta$.
```

```{prf:proof} of [](#prop-three-space-nine-short-layout)
:nonumber:

Start inside a strict sign pattern for $D$. Each of its four cosines changes
sign once before the antipode. The $D$ pattern occurs before the first or
after the last crossing. The $E$ pattern requires exactly one pair of
opposite edge signs to have flipped. Both diagonals occur on sets of
positive measure, so the two crossings of that pair precede the two of the
other pair. This gives one open sector per diagonal on the circle modulo
$\pi$. A positive gap has a single crossing at each end.

On a sector $(a,b)$ of width greater than $\theta$, the initial block
$(a,b-\theta)$ and terminal block $(a+\theta,b)$ are pure and opposite,
one diagonal and one fifth-color state $X$. Indeed, on the overlap a
diagonal support and its step translate are disjoint by
[](#thm-three-space-nine-diagonal-contact). They cover the overlap because
$X$ cannot occupy two open patches one step apart. Connectedness fixes
their order.

If both gaps vanish, the four sectors on the full circle have lengths
$\alpha,\pi-\alpha,\alpha,\pi-\alpha$. If $\alpha\leq\theta$, the long
sector $(\alpha,\pi)$ has opposite blocks. An initial diagonal forces the
other diagonal just before $\pi+\alpha$ by shifting its terminal $X$ block
forward. A terminal diagonal forces the other diagonal just after zero by
shifting its initial $X$ block backward. Either gives antipodal contact of
opposite diagonal supports. Hence both sector lengths exceed $\theta$.
Around the four sectors, an initial diagonal precludes a terminal diagonal
at the antipodal boundary. The four initial blocks must therefore all use
their diagonals or all use $X$. Reverse orientation in the latter case.
The first two initial blocks and the step translate of the first terminal
block now give exactly the three pure intervals excluded by
[](#prop-three-space-nine-cross-chords).

Orient $D$ so that a positive gap follows $(0,l)$. If $l>\theta$ and
the initial block were $X$, the terminal block would give diagonal support
at $l$. Shifting the gap backward forces the diagonal just right of
$l-\theta$, violating [](#thm-three-space-nine-diagonal-contact) at the
simple endpoint $l$. Thus $D$ occurs just after zero and $X$ just after
$\theta$. Also $l\leq2\theta$, since the opposite blocks cannot overlap.
When $l=\theta$ the following gap gives the same two local assignments.
They hold on both antipodal copies. The diagonal support at $\pi$ excludes
$E$ near zero, so $X$ occurs just before zero and forces $D$ just before
$\theta$. The $X$ just after $\theta$ forces $E$ just after $2\theta$,
since $l\leq 2\theta<\pi$. This contradicts
[](#prop-three-space-nine-one-sided-chords).
```

## The rainbow circle

```{prf:theorem} A rainbow circle on the unit sphere
:label: thm-three-space-nine-rainbow-circle

Let five pairwise disjoint Borel classes cover almost all of the unit
sphere, with each class avoiding unit chords. Some plane circle meets
all five classes.
```

```{prf:proof} of [](#thm-three-space-nine-rainbow-circle)
:nonumber:

If every plane circle missed a class, [](#thm-three-space-nine-diagonal-states)
would supply the three angular states $D,X,E$. By
[](#prop-three-space-nine-short-layout) each diagonal support lies in the
two closed lifts of an interval shorter than $\theta$. It misses its own
step translate, since the two lifts are separated by more than $\theta$.
The two diagonals can meet only at an endpoint of a zero gap. There is at
most one such endpoint modulo $\pi$, and antipodal separation allows at
most one of its two lifts to be a contact. Call the contact $p$, choosing
any $p$ if there is none.

Order the states $D<X<E$. An increasing step is possible at $t$ if the
supports at $t$ and $t+\theta$ contain an increasing pair. Define decreasing
steps the same way. These two sets are closed and together cover the circle
by almost-everywhere properness. If both orders are possible, then either
one endpoint supports both diagonals or a diagonal occurs at both endpoints.
The latter has been excluded. Thus on the connected arc from $p$ to
$p+2\pi-\theta$ the order is constant. Its length exceeds $2\theta$, so
there is an open interval of starting points for which three successive
steps start on this arc. Almost every such start gives four states in
strict order, which is impossible with three states.
```

## Formalization and sources

The two conjuncts of the main declaration record the two coloring
conventions. The first excludes a Lebesgue measurable proper coloring with
values in `Fin 8`. The second bounds Mathlib's chromatic number of the
unit-distance graph, which allows arbitrary color classes. The transfer
from an arbitrary coloring to independent Borel sets comes from the
[earlier three-space entry](../three-space-coloring/index.md).

The cubical fixed-point argument uses three modules adapted from
[harfe's Lean formalization](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c).
They carry the [original MIT license](CUBICAL-LICENSE.txt).
The graph realizations, disk extensions and limits of continua adapt
[OpenAI's plane-coloring formalization](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PlaneColoring)
under the [Apache License 2.0](LICENSE.txt).

```{literalinclude} ../../lean/Lemmata/ThreeSpaceNine/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/three-space-nine.md
```
