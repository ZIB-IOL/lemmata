---
title: Unit-distance colorings of Euclidean space and its spheres
---

```{include} ../_generated/provenance/three-space-color-bounds.md
```

A proper coloring of a set in Euclidean space assigns different colors to every pair of points at distance one. On the unit sphere $S^2$ this is **chord distance**. Write $\chi(\mathbb R^3)$ for the ordinary chromatic number of three-space and $\chi_{\mathrm m}(S^2)$ for the least number of colors in a proper coloring of the entire sphere whose color classes are measurable for the completion of surface measure.

Nico Pelleriti proved that $\chi(\mathbb R^3)\ge 9$ in [](#thm-three-space-nine). We use his spatial overlap estimates, spherical traces and rainbow-circle theorem to compare the two chromatic numbers. The comparison gives a sufficient condition for ten ordinary colors. A local closure argument forces positive-length circle contact for nine Borel colors. It gives ten colors on a cube of side three for color classes made of countably many polytopes, and ten colors in space for convex tilings. Whether arbitrary spatial colorings require ten remains open here.

The [higher-dimensional results](#sec-three-space-color-bounds-higher-dimensions) give $\binom{d+1}{2}$ colors on $S^{d-1}$ for countable unions of spherical polytopes and $\binom{d+2}{2}$ on a spatial cube of side three for countable unions of Euclidean polytopes. At $d=4$ the two bounds are 10 and 15. For unrestricted four-space, the [four-dimensional deduction](#prop-three-space-color-bounds-four-space-conditional) gives 12 colors from two analytic palette reductions and a five-color bound on a two-sphere. Lean verifies this deduction with the three inputs as hypotheses.

## Passing from space to the sphere

```{prf:theorem} The sphere gives a spatial lower bound
:label: thm-three-space-color-bounds

$$
\chi(\mathbb R^3)\ \ge\ \chi_{\mathrm m}(S^2)+3.
$$
```

```{prf:theorem} Removing three labels
:label: thm-three-space-color-bounds-reduction

For every integer $m\ge 1$, a proper coloring of $\mathbb R^3$ with $m+3$ labels yields an everywhere proper, surface-measurable coloring of $S^2$ with $m$ labels. In particular, excluding six measurable colors on the sphere would exclude nine ordinary colors in space.
```

```{prf:proof} of [](#thm-three-space-color-bounds-reduction)
:nonumber:

Transfer the arbitrary spatial coloring to disjoint Borel independent sets covering almost all of space, as in [](#lem-three-space-nine-borel-reduction). For each label, average the indicator of its set over balls of radius $r$. A set of labels *persists* at $x$ if the integral of the product of those averages over every fixed ball about $x$ fails to be $o(r^2)$ as $r\downarrow 0$.

Some three labels persist together. Indeed, if every persistent face had at most two vertices, coning its realization to a fixed vertex would give a filling in the two-dimensional skeleton of the label simplex. Pelleriti's cube-cover obstruction, applied to this finite palette, excludes such a filling. At the resulting triple, take a limiting spherical trace with zero mass on all three labels. Its other $m$ labels yield a measurable weak coloring. The spherical completion theorem makes it proper at every unit chord, including chords with an endpoint in the exceptional null set. See [](#thm-three-space-nine-cube) and [](#thm-three-space-coloring-completion).
```

```{prf:proof} of [](#thm-three-space-color-bounds)
:nonumber:

Fifteen spatial colors suffice by [](#thm-three-space-coloring-ordinary), so a least spatial palette size $k$ exists. Since $k\ge 9$, apply [](#thm-three-space-color-bounds-reduction) with $m=k-3$.
```

Two further constraints apply to a hypothetical nine-coloring. In the statements below a spatial *palette* consists of disjoint independent Borel sets covering almost all of space.

```{prf:theorem} Persistent triples at a common center
:label: thm-three-space-color-bounds-core

An ordinary spatial nine-coloring yields a nine-class palette, a point $x$, and a nonempty family of triples of labels. Every pair in a triple occurs in a second triple. Each triple persists at $x$ and admits a trace there in which its three labels have zero mass.
```

```{prf:proof} of [](#thm-three-space-color-bounds-core)
:nonumber:

A persistent face of size at least four supplies the four triangles on four of its vertices. If all faces have size at most three, apply the cube obstruction and remove triangles with a free edge. If peeling removes every triangle, the corresponding deformation gives the forbidden filling. The surviving triangles have the stated pair property. Persistence gives a trace for each at the same center.
```

```{prf:theorem} A four-label overlap decays locally
:label: thm-three-space-color-bounds-overlap

Let $C$ be a nine-class palette, $x\in\mathbb R^3$, and $T$ any five labels. For some $i\in T$ and $R>0$,
$$
\int_{\overline B(x,R)}\prod_{j\in T\setminus\{i\}}
 \frac{|C_j\cap B(y,r)|}{|B(y,r)|}\,dy=o(r^2)\qquad(r\downarrow0).
$$
```

```{prf:proof} of [](#thm-three-space-color-bounds-overlap)
:nonumber:

Group the five labels of $T$ together and make each of the four other labels a singleton group. If all four-label subsets of $T$ persist, downward closure gives the persistent subsets needed for the five-group construction. Its five-class sphere palette has no rainbow circle, contrary to [](#thm-three-space-nine-rainbow-circle).
```

## Positive-length contact near every unit cube

Let $Q$ be a closed axis-parallel cube of side one and let $D=\{z:\operatorname{dist}(z,Q)\le 1\}$. For a unit segment $xy$, write $C(x,y)=S(x,1)\cap S(y,1)$. This is a circle of radius $\sqrt{3}/2$. Its angular measure in Lean and its Euclidean arc length differ by the constant factor $\sqrt{3}/2$.

```{prf:theorem} A positive-length contact based in the cube
:label: thm-three-space-color-bounds-circle-contact

In every proper Borel coloring of $D$ with nine labels, there are $x\in Q$, a unit neighbor $y$, and a color class $A$ such that
$$
(x\in\overline A\ \text{or}\ y\in\overline A)
\qquad\text{and}\qquad
\operatorname{length}\bigl(A\cap C(x,y)\bigr)>0.
$$
The circle and both endpoints lie in $D$. The closure condition may hold at either endpoint. In fact, any $x$ belonging to four distinct color closures can serve as the first endpoint if its unit sphere is covered by the nine classes.
```

```{prf:corollary} A local ten-color criterion
:label: cor-three-space-color-bounds-circle-ten

Suppose a finite proper Borel coloring covers $D$. If $A\cap C(x,y)$ has arc length zero for every $x\in Q$, every unit neighbor $y$, and every color class $A$ whose closure contains $x$ or $y$, then the coloring uses at least ten labels.
```

```{prf:proof} of [](#cor-three-space-color-bounds-circle-ten)
:nonumber:

Pad any smaller palette with empty classes to obtain nine labels and apply [](#thm-three-space-color-bounds-circle-contact).
```

```{prf:lemma} The limiting component diameter is at most one
:label: lem-three-space-color-bounds-component-diameter

Let $A$ be a Borel unit-distance-independent set in three-space. Fix a compact set $K$, a positive density threshold $\alpha$, a number $d>1$, and positive radii $r_n\to 0$. For all sufficiently large $n$, every connected subset of $K$ on which the proportion of $A$ in each radius-$r_n$ ball exceeds $\alpha$ has diameter at most $d$.
```

```{prf:proof} of [](#lem-three-space-color-bounds-component-diameter)
:nonumber:

Otherwise, pass to a subsequence of connected sets with endpoints $u_n,v_n$ more than $d$ apart and $u_n\to u$. Every neighborhood of $u$ contains positive volume of $A$, hence a density-one point $z$. Choose $z$ close enough that eventually $\|u_n-z\|<\min(1,d-1)$. Then $\|v_n-z\|>1$. The connected set contains a point $w_n$ at distance exactly one from $z$. Translating the two averaging balls onto each other shows that the densities of $A$ at $w_n$ and $z$ sum to at most one. The first exceeds $\alpha$ and the second tends to one, a contradiction.
```

```{prf:theorem} Four closures in the closed unit cube
:label: thm-three-space-color-bounds-cube-closures

If finitely many disjoint Borel unit-distance-independent sets cover almost all of $D$ with respect to volume, then some $x\in Q$ belongs to the closures of four distinct sets.
```

```{prf:proof} of [](#thm-three-space-color-bounds-cube-closures)
:nonumber:

Enlarge $Q$ slightly to a cube of side $s>1$ inside the interior of $D$. For $k$ sets, their ball densities sum to one on the enlarged cube for sufficiently small radii. The open sets where a density exceeds $1/(k+1)$ therefore cover the cube. If their multiplicity were at most three, the cube-cover theorem would give a connected subset of one of them meeting opposite faces, at least $s$ apart. Apply [](#lem-three-space-color-bounds-component-diameter) with $1<d<s$. Passing first to zero averaging radius gives four closures meeting in the enlarged cube. Then let $s\downarrow1$. Compactness and the finiteness of the palette keep the same four labels along a subsequence and give a point in the closed cube $Q$.
```

```{prf:proof} of [](#thm-three-space-color-bounds-circle-contact)
:nonumber:

Choose $x$ in four color closures by [](#thm-three-space-color-bounds-cube-closures). Suppose every contact at a segment based at this $x$ has zero length. For each of the four colors, average its trace on the common-neighbor circle over rotations about $x$. Fubini's theorem and the uniform surface distribution of each rotated point imply that the color has zero area on $S(x,1)$. The other five colors cover almost all of that sphere. Pelleriti's spherical component estimate and crossing argument give a point $y$ on the sphere in three of those five closures.

On $C(x,y)$ the four colors at $x$ and the three at $y$ all have zero length by assumption. Only two labels remain to cover almost the entire circle. Its unit-chord rotation has angle $\theta$ with $\cos\theta=1/3$ and $\theta/\pi$ irrational. A measurable two-coloring would alternate under that rotation and be invariant under its ergodic double step. This contradicts properness.
```

```{prf:corollary} Positive-length contact after countably many omissions
:label: cor-three-space-color-bounds-countable-holes

Let $E\subseteq D$ be countable. Every proper Borel nine-coloring of $D\setminus E$ still has a segment based at $x\in Q$ and a color $A$ as in [](#thm-three-space-color-bounds-circle-contact). Both the closure and the positive-length trace refer to the colored set $A$ itself.
```

```{prf:proof} of [](#cor-three-space-color-bounds-countable-holes)
:nonumber:

The proof needs coverage almost everywhere for volume in $D$ and almost everywhere for arc length on every circle based in $Q$. The latter implies surface-almost-everywhere coverage on the sphere about $x$ by the same rotation average applied to the uncovered set. Countably many omitted points have zero volume and zero arc length on every circle, so all three covering steps apply.
```

```{prf:theorem} Uncountable same-color contacts
:label: thm-three-space-color-bounds-contact

In every proper Borel nine-coloring of three-space, some color class $A$ has a point $x\in\overline A$ for which $A\cap S(x,1)$ is uncountable.
```

```{prf:proof} of [](#thm-three-space-color-bounds-contact)
:nonumber:

A positive-length subset of the common-neighbor circle is uncountable and belongs to the unit sphere about either endpoint. Take the endpoint in the closure of its color class in [](#thm-three-space-color-bounds-circle-contact).
```

## Ten colors for convex pieces and tilings

```{prf:theorem} Countably many convex pieces per color
:label: thm-three-space-color-bounds-convex-pieces

Let finitely many disjoint Borel unit-distance-independent classes cover $D$. Suppose each class is a countable union of convex pieces, each with at most countably many extreme points. Then at least ten classes are needed. The pieces may accumulate and may have any affine dimension.
```

```{prf:proof} of [](#thm-three-space-color-bounds-convex-pieces)
:nonumber:

Let $P\subset A$ be one piece. For a point $w\in A$, all distances from $w$ to $P$ lie on the same side of one, since $P$ is connected and $A$ is independent. The sets of centers for which all distances are at most one, or all are at least one, are both closed. Their union therefore contains $\overline A$, even when a sequence approaching the center visits infinitely many pieces.

Fix $w\in\overline A$. If $P$ lies inside the closed unit ball about $w$, every point of $P\cap S(w,1)$ is extreme in $P$ by strict convexity of the ball. If $P$ stays outside the open ball, the midpoint of two distinct contacts would lie in its interior, so there is at most one contact. Taking the countable union over the pieces shows that $A\cap S(w,1)$ is countable. The local ten-color criterion now applies.
```

```{prf:theorem} The gap left by nine partial colors
:label: thm-three-space-color-bounds-gap

Let $A_1,\ldots,A_9$ be disjoint independent Borel sets, each a countable union of convex pieces with at most countably many extreme points per piece. Let $H=D\setminus\bigcup_i A_i$ be the set they leave uncovered. Then at least one of the following holds.

- $H$ has positive three-dimensional volume.
- There is a unit segment $xy$ with $x\in Q$ such that $H\cap C(x,y)$ has positive arc length.

In particular, $H$ is uncountable.
```

```{prf:proof} of [](#thm-three-space-color-bounds-gap)
:nonumber:

Suppose $H$ has zero volume and zero length on every circle based in $Q$. Volume coverage gives four closures at some $x\in Q$. The circle hypothesis supplies almost-everywhere coverage of every common-neighbor circle at that $x$ and hence of $S(x,1)$ by rotation averaging. The argument of [](#thm-three-space-color-bounds-circle-contact) forces a positive-length same-color contact. The convex-piece argument in [](#thm-three-space-color-bounds-convex-pieces) makes every such contact countable, a contradiction.
```

```{prf:corollary} Ten colors on a cube of side three
:label: cor-three-space-color-bounds-polytopal-cube

A proper coloring of the closed cube $[0,3]^3$ whose color classes are countable unions of polytopes requires at least ten colors. The same holds for any translate. Here a polytope is the convex hull of finitely many points, including lower-dimensional hulls.
```

```{prf:proof} of [](#cor-three-space-color-bounds-polytopal-cube)
:nonumber:

Take $Q=[1,2]^3$. Its closed unit neighborhood lies in $[0,3]^3$. Every polytope is compact and its extreme points are among its generating vertices, so each color class is Borel and satisfies [](#thm-three-space-color-bounds-convex-pieces).
```

```{prf:theorem} Convex tilings require ten colors
:label: thm-three-space-color-bounds-tilings

Let a locally finite family of closed convex sets with nonempty interiors cover $\mathbb R^3$, with distinct interiors disjoint. Any proper finite coloring constant on the interior of each cell uses at least ten colors. The boundary values may be assigned arbitrarily subject to properness.
```

```{prf:proof} of [](#thm-three-space-color-bounds-tilings)
:nonumber:

Choose one direction transverse to the cell boundaries so that from each point sufficiently short translations in that direction enter the interior of one fixed incident cell. Use that cell's label. This gives a Borel coloring. For any unit pair, a common sufficiently short translation puts both points in their selected interiors and preserves their distance, so the new coloring is proper.

For two cells of the same label, all distances between their interiors lie on the same side of one, by convexity and properness. Their closures satisfy the corresponding weak inequality. Fix a point $x$ in a color closure. Local finiteness places it in an incident cell of that label. Each other cell of that label lies inside or outside the closed unit ball about $x$, allowing equality on the sphere. In the inside case each contact is an extreme point of the cell. Extreme points are countable because their finite lists of incident cells distinguish them. In the outside case strict convexity of the ball allows at most one contact per cell. Only finitely many cells meet the sphere. These countable contacts contradict [](#thm-three-space-color-bounds-contact) if nine labels suffice.
```

## Six colors near every unit sphere

```{prf:theorem} A finite graph in every neighborhood
:label: thm-three-space-color-bounds-shell

For every $p\in\mathbb R^3$ and every open set $U$ containing the whole sphere $S(p,1)$, there is a finite $V\subset U$ whose induced unit-distance graph has chromatic number at least six.
```

```{prf:proof} of [](#thm-three-space-color-bounds-shell)
:nonumber:

Compactness of the sphere puts an open shell of positive thickness inside $U$. First suppose five measurable independent sets cover almost all of that shell. On a compact inner annulus the region where at least three ball densities are large has volume at least a positive multiple of $r^2$ along a sequence $r\downarrow0$. An odd closed walk of unit chords near a latitude circle forces one of these three labels to have spherical average bounded below. Integrating gives a lower bound of order $r^2$ on the sum of the ball densities weighted by the squares of their spherical averages. The local moment estimate for independent sets makes this sum $o(r^2)$.

For an arbitrary five-coloring, first repeat separated copies of the shell and use fresh labels elsewhere. In the transfer of @koshelev2026ordinary, mark each point by its distance to the nearest algebraic point carrying a fresh label, truncated at one. This Lipschitz function survives the two projections to continuous vectors. A sampled Borel palette then uses only the five permitted labels almost everywhere in a positive-width shell, contradicting the measurable obstruction. Thus $U$ has no ordinary five-coloring. Compactness of the product of finite color spaces gives the finite witness.
```

```{prf:corollary} Six closures meet each unit sphere
:label: cor-three-space-color-bounds-closures

In any finite proper coloring of $\mathbb R^3$, every unit sphere meets the closures of at least six distinct color classes.
```

```{prf:proof} of [](#cor-three-space-color-bounds-closures)
:nonumber:

If at most five closures met the sphere, removing all the other color closures would leave an open neighborhood of the sphere colored with at most five labels. Apply [](#thm-three-space-color-bounds-shell).
```

```{prf:corollary} A uniform volume gap
:label: cor-three-space-color-bounds-volume

Fix $p\in\mathbb R^3$ and $\varepsilon>0$. There is $\delta>0$ such that any five independent Borel sets leave uncovered volume at least $\delta$ in $\{z:\lvert\|z-p\|-1\rvert<\varepsilon\}$.
```

```{prf:proof} of [](#cor-three-space-color-bounds-volume)
:nonumber:

Choose a finite witness in the shell of half the thickness. Every sufficiently small translate stays in the original shell and has an uncovered vertex. Integrate over those translations and sum over the vertices to obtain a positive lower bound independent of the five sets.
```

## Finite certificates for ten ordinary colors

```{prf:theorem} A weighted drawing criterion
:label: thm-three-space-color-bounds-weighted

Let a finite graph be drawn in $\mathbb R^3$ with positive edge lengths $r_e$ and nonnegative weights $w_e$. Suppose every assignment of nine colors incurs monochromatic edge weight at least $M$. Define
$$
D(r)=\begin{cases}
 \tfrac7{12}(r^{-1}-1),&0<r\le1,\\
 \tfrac34(1-r^{-1}),&r\ge1.
\end{cases}
$$
If $\sum_e w_eD(r_e)<M$, then $\chi(\mathbb R^3)\ge10$.
```

```{prf:proof} of [](#thm-three-space-color-bounds-weighted)
:nonumber:

A spatial nine-coloring supplies nine independent Borel classes covering almost all of space. Average the monochromatic weight of a rotated and translated drawing in a ball of radius $R$. Every placement has conflict weight at least $M$ outside a null set. On the other hand, the spherical autocorrelation of each color vanishes at distance one. Its radial Fourier multiplier, together with the identity that the nine indicators sum to one on the ball, bounds the expected weight. As $R$ tends to infinity the normalized window spectrum concentrates at zero. The resulting bound is $M\le\sum_e w_eD(r_e)$, contradicting the hypothesis.
```

```{prf:corollary} The thin-slab criterion
:label: cor-three-space-color-bounds-slab

Suppose a finite graph is realized with unit-length edges in $\mathbb R^3\times[0,1/100]^6$, requires at least ten colors, and has at most $10{,}155$ edges. Then $\chi(\mathbb R^3)\ge10$.
```

```{prf:proof} of [](#cor-three-space-color-bounds-slab)
:nonumber:

After projection to the first three coordinates each edge length $d$ satisfies $1-6/10{,}000\le d^2\le1$. Dilate the projection by $7617/7616$. Throughout that interval $D((7617/7616)d)<1/10{,}155$. Give every edge weight one and use $M=1$ in [](#thm-three-space-color-bounds-weighted). Constructing a graph satisfying these hypotheses remains open here.
```

```{prf:proposition} Projected cubic grids
:label: prop-three-space-color-bounds-grid

If the first three coordinates of every vertex of a unit-edge slab drawing lie on $(1/m)\mathbb Z^3$ for an integer $1\le m\le70$, the graph admits an eight-coloring.
```

```{prf:proof} of [](#prop-three-space-color-bounds-grid)
:nonumber:

Scale the projected coordinates by $m$. The squared distance of each edge is a positive integer in $[m^2-6m^2/10{,}000,m^2]$. It must be one of $m^2-2,m^2-1,m^2$. Coordinate parity and division by two give an eight-coloring of the integer lattice simultaneously excluding those three squared distances.
```

```{prf:proposition} Ten-vertex complete graphs
:label: prop-three-space-color-bounds-clique

For ten distinct points in $\mathbb R^3$, give each unordered pair $ij$ a nonnegative weight $w_{ij}$. Then $\sum_{i<j} w_{ij}D(\|p_i-p_j\|)$ is at least the minimum monochromatic edge weight over all nine-color assignments.
```

```{prf:proof} of [](#prop-three-space-color-bounds-clique)
:nonumber:

A nine-color assignment can make any chosen pair the only monochromatic pair. Hence every weight is at least the minimum conflict weight. Affine dependence among any five or more of the points gives a vertex where the sum of the incident quantities $\min(1,|r^2-1|)$ is at least one. Inductively deleting such a vertex shows that the sum of these quantities over the 45 edges is at least six. Comparing each with $D(r)$ gives a total unweighted cost of at least $\frac92(1-1/\sqrt2)>1$, which proves the weighted inequality.
```

(sec-three-space-color-bounds-higher-dimensions)=
## Unit-distance colorings in arbitrary dimension

Let $S^m(r)$ be the round $m$-sphere of radius $r$ with Euclidean chord distance, and write $S^m=S^m(1)$. Write $\chi_{\mathrm m}$ for the chromatic number with respect to completed surface measure. A coloring must separate **every** pair at distance one. For the spatial results, let $Q=a+[0,1]^d$ and let $D=Q+\overline B(0,1)$ be its closed unit neighborhood.

### Polytope colorings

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

### A circle of common unit neighbors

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

### From a spatial coloring to a measurable spherical coloring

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

### The unrestricted argument and its hypotheses

The [four-dimensional deduction](#prop-three-space-color-bounds-four-space-conditional) uses two palette reductions. Their analytic arguments are given here. Lean checks the iteration and its numerical consequences with the reductions as explicit hypotheses.

$$
\chi(\mathbb R^d)\ge d+\chi_{\mathrm m}(S^{d-1})\quad(d\ge3),
\qquad
\chi_{\mathrm m}(S^m(r))\ge m+\chi_{\mathrm m}\!\left(S^{m-1}\!\left(\sqrt{1-\frac1{4r^2}}\right)\right)
\quad(m\ge3,\ r>1/\sqrt2).
$$

**Spatial overlap.** Start with a proper $k$-coloring of $\mathbb R^d$. The ordinary-to-measurable transfer gives disjoint Borel unit-independent sets $A_1,\ldots,A_k$ covering almost all of space. See @koshelev2026ordinary in dimension three and Theorem 1.1 of @davies2026measurable in higher dimensions. Write $p_i^\epsilon(x)$ for the fraction of $B(x,\epsilon)$ in $A_i$. In a fixed box $K$, place a horizontal $(d-1)$-cube of side two at every height in $[0,1]$. At sufficiently small scales along a common sequence, the component-diameter argument of [](#lem-three-space-color-bounds-component-diameter) makes every component of $\{p_i^\epsilon>1/(2k)\}$ too small to meet opposite faces of a slice. The cube covering lemma forces $d$ distinct labels above this threshold somewhere on each slice. Ball fractions have Lipschitz constant $O(1/\epsilon)$ by the translated-ball symmetric-difference estimate. At heights spaced $3\epsilon$ apart, thicken the meeting points to disjoint balls of radius $c\epsilon$. For $\alpha=1/(4k)$ this gives
$$
\big|\{x\in K:\#\{i:p_i^\epsilon(x)>\alpha\}\ge d\}\big|\ \gtrsim\ \epsilon^{d-1}.
$$

**Smoothing at unit distance.** Let $\sigma$ be unit-sphere probability and choose a bounded ball $B_0$ containing the closed two-neighborhood of $K$. Put $g_i=\sigma*1_{A_i\cap B_0}$. It vanishes on $A_i$ by independence. The Fourier transform of $\sigma$ decays as $O((1+|\xi|)^{-s})$ for $s=(d-1)/2$, by the spherical Bessel formula, so $g_i\in H^s(\mathbb R^d)$. For any $g\in H^s$ vanishing on a measurable set $A$, its weak derivatives through order $\lfloor s\rfloor$ vanish almost everywhere on $A$. This follows by absolute continuity on almost every coordinate line, then induction on derivative order. Subtract the Taylor polynomial through $\lfloor s\rfloor$ from translation by $h$. Its Fourier remainder is $O(|h\cdot\xi|^s)$ and is $o(|h\cdot\xi|^s)$ at zero. Plancherel and dominated convergence give $\sup_{|h|\le\epsilon}\int_A|g(y+h)|^2\,dy=o(\epsilon^{2s})$. Averaging over the ball yields
$$
\int_K p_i^\epsilon(x)\,g_i(x)^2\,dx=o(\epsilon^{d-1}).
$$

**A uniform obstruction on the target sphere.** Let $T$ average a function over the unit-chord neighbors on a round sphere of dimension at least two, at normalized height $t\in(-1,1)$. The operator is compact. In two successive steps from $u$ the endpoint height is $t^2+(1-t^2)Z$, where $Z$ is a coordinate of a uniform point on the sphere of tangent directions. This law has a density. Rotation invariance gives an integrable zonal kernel for $T^2$. Truncating it gives Hilbert–Schmidt kernels with uniformly vanishing tail masses in rows and columns. Thus $T^2$, and hence the self-adjoint $T$, is compact.

If $k-q$ measurable colors are insufficient on that sphere and $k\ge q$, there is an $\eta>0$ such that in every almost-everywhere covering independent Borel $k$-palette, each group of $q$ labels contains a class of normalized area at least $\eta$. Otherwise fix the vanishing group along a subsequence and take weak $L^2$ limits $f_i$ of all the indicators. The limits are nonnegative, sum to one and vanish on the discarded labels. Compactness gives $\langle f_i,Tf_i\rangle=0$. Selecting the first positive surviving coordinate gives zero conflict probability on a uniformly rotated unit edge. Prescribe this Borel coloring on its rotation-density-one points. For any finite configuration, a small random rotation preserves the finitely many prescribed labels with positive probability, and gives zero edge conflicts almost surely. Compactness of the product of finite label spaces gives an everywhere proper coloring agreeing with these prescriptions, measurable for the completion. This contradicts the assumed obstruction. For almost every $x\in K$ the palette covers $x+S^{d-1}$ almost everywhere by Fubini. With $q=d$, one of the $d$ large ball colors therefore has $g_i(x)\ge\eta$ on the overlap set. The lower bound on its volume contradicts the summed little-$o$ estimate. A regular unit simplex already gives $k\ge d+1$ in space.

**Reduction within a sphere.** Normalize $S^m(r)$ to unit radius. The forbidden chord becomes $b=1/r<\sqrt2$ and the unit-neighbor height is $h=1-b^2/2$. Take independent Borel cores of a completed-measurable coloring. Average their indicators under the same smooth rotation density supported within $O(\epsilon)$ of the identity. The resulting fractions $p_i^\epsilon$ have Lipschitz constant $O(1/\epsilon)$ by rescaling a smooth bump in exponential coordinates. Along a common subsequence they converge almost everywhere to the indicators. Choose $b<a<\sqrt2$. At late scales the positive-threshold components have diameter at most $a$. Slice an equatorial band by horizontal $(m-1)$-spheres of radii greater than $a/\sqrt2$. On each slice the partition-of-unity argument of [](#lem-three-space-color-bounds-round-closures) gives a meeting of $m$ labels. Thickening points at heights $3\epsilon$ apart gives an $m$-label overlap of area $\gtrsim\epsilon^{m-1}$.

The latitude average $T_h$ gains $s=(m-1)/2$ Sobolev derivatives. Its multiplier on degree-$\ell$ harmonics is the normalized zonal harmonic at $h$. To obtain it, average $(\langle u,x\rangle+i\langle v,x\rangle)^\ell$ over unit $v\perp u$. The polynomial is harmonic and its average is the unique zonal harmonic taking value one at the pole. The multiplier is bounded by
$$
C_m\int_0^\pi e^{-c_h\ell\sin^2\phi}\sin^{m-2}\phi\,d\phi
\ \le\ C_{m,h}(1+\ell)^{-(m-1)/2},
$$
using $|h+i\sqrt{1-h^2}\cos\phi|^\ell$ in the integral. For $g_i=T_h1_{A_i}$ the derivatives through $\lfloor s\rfloor$ vanish almost everywhere on $A_i$ in smooth charts. The generator of a unit-speed rotation has norm at most $\sqrt{\ell(\ell+m-1)}$ on degree $\ell$, by the spherical gradient bound. Subtracting the rotation Taylor polynomial and summing the squared remainders over the harmonic degrees gives $\int p_i^\epsilon g_i^2=o(\epsilon^{m-1})$. Indeed, after division by $\epsilon^s$ the remainder tends to zero on every fixed degree and is dominated in $L^2$ by the $H^s$ bound. Almost every pole has an almost-everywhere covered neighbor sphere, of radius $\sqrt{1-1/(4r^2)}$. Its dimension is at least two, and its own unit-chord latitude is nondegenerate. Apply the uniform obstruction there with $q=m$. If $k-m$ colors were insufficient, the summed integral would be bounded below by a positive constant times $\epsilon^{m-1}$ on account of the band overlap. This proves the spherical comparison.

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

The first two hypotheses force $k-3\ge5$ on $S^3$. Applying the third now gives $k-4\ge8$ in $\mathbb R^4$. The five-color input is the irrational-angle case of @malen2014measurable, Theorem 1.1. Here the unit-chord angle on the last circle has cosine $1/4$. The spatial and spherical overlap arguments above supply hypotheses 2 and 3 on paper. For comparison, Table 1 of @davies2026measurable gives 11 for unrestricted four-space.
```

### A reusable continuous-vector lemma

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

One application uses the [planar rigidity theorem](https://github.com/openai/math/blob/main/lean/OAI/Analysis/PlaneSpectrum/Ergodicity.lean). Restrict a proper coloring of $\mathbb R^d$ to its real algebraic points and split these as an algebraic plane $E$ and its complement $B$. The discrete group generated by translations and algebraic rotations of $E$ is amenable, so the compact space of proper colorings carries an invariant probability. Let $e_i$ indicate color $i$ at the origin. Project first onto $E$-continuous vectors, writing $f_i=P_E e_i$. Polarizing planar rigidity against translations in $B$ gives $\langle f_i,T_{(z,y)}f_i\rangle=0$ at algebraic unit vectors with $z\ne0$. For a small algebraic displacement $b\in B$, correct the horizontal component to $z_b=z\sqrt{(1-\|y+b\|^2)/(1-\|y\|^2)}$. Horizontal continuity and $z_b\to z$ show $\langle f_i,T_{(z,y+b)}f_i\rangle\to0$. By [](#cor-three-space-color-bounds-projected-correlation) the second projection, onto $B$-continuous vectors, preserves the zero correlation at $(z,y)$.

Both projections preserve the order interval $[0,1]$ by [](#lem-three-space-color-bounds-local-projection) and fix constants. The jointly continuous translated fields therefore extend to $\mathbb R^d$ with nonnegative coordinates summing to one, and their same-color correlations vanish at every unit displacement by density. Take jointly measurable representatives by summable $L^2$ approximation and sample the first positive coordinate. Fubini gives one sample with zero overlap for a countable dense set of unit displacements on every bounded box. Continuity of translations in $L^1_{\mathrm{loc}}$ gives zero overlap for every unit displacement. The density-one points of the sampled classes are disjoint Borel independent sets covering almost all of space. The projection lemma and its zero-correlation consequence above are formalized in Lean.

The spatial and spherical arguments extend [Pelleriti's formalization](../three-space-nine/index.md) and its [predecessor](../three-space-coloring/index.md). The localized transfer uses Henry Bass's Lean implementation. The adapted proofs and this entry are distributed under the [Apache 2.0 license](LICENSE.txt).

```{literalinclude} ../../lean/Lemmata/ThreeSpaceColorBounds/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/three-space-color-bounds.md
```
