---
title: Unit-distance colorings of Euclidean space and its spheres
---

```{include} ../_generated/provenance/three-space-color-bounds.md
```

A proper coloring of a set in Euclidean space assigns different colors to every pair of points at distance one. On the unit sphere $S^2$ this is **chord distance**. Write $\chi(\mathbb R^3)$ for the ordinary chromatic number of three-space and $\chi_{\mathrm m}(S^2)$ for the least number of colors in a proper coloring of the entire sphere whose color classes are measurable for the completion of surface measure.

Nico Pelleriti proved that $\chi(\mathbb R^3)\ge 9$ in [](#thm-three-space-nine). We use his spatial overlap estimates, spherical traces and rainbow-circle theorem to compare the two chromatic numbers. The comparison gives a sufficient condition for ten ordinary colors. A local closure argument forces positive-length circle contact for nine Borel colors. It gives ten colors on a cube of side three for color classes made of countably many polytopes, and ten colors in space for convex tilings. Whether arbitrary spatial colorings require ten remains open here.

The [higher-dimensional results](higher-dimensions.md) give $\binom{d+1}{2}$ colors on $S^{d-1}$ for countable unions of spherical polytopes and $\binom{d+2}{2}$ on a spatial cube of side three for countable unions of Euclidean polytopes. At $d=4$ the two bounds are 10 and 15. For unrestricted four-space, the [companion manuscript](sphere-bounds.pdf) gives a written argument for 12 colors. The formal [four-dimensional deduction](#prop-three-space-color-bounds-four-space-conditional) states its palette-reduction hypotheses explicitly.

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

The spatial and spherical arguments extend [Pelleriti's formalization](../three-space-nine/index.md) and its [predecessor](../three-space-coloring/index.md). The localized transfer uses Henry Bass's Lean implementation. The adapted proofs and this entry are distributed under the [Apache 2.0 license](LICENSE.txt).

```{literalinclude} ../../lean/Lemmata/ThreeSpaceColorBounds/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/three-space-color-bounds.md
```
