---
title: Facet hitting in matroid base polytopes and pyramids
---

```{include} ../_generated/provenance/aprile-facet-hitting.md
```

How many vertices of a polytope are needed to meet every facet? Aprile's protocol converts a small hitting family of matroid bases into a small linear extended formulation. For a square grid, an optimal extended formulation has linear size in the number of graph vertices, yet a hitting family needs exponential size. An opposite separation occurs for 0/1 pyramids. Two vertices suffice to hit every facet even when every linear extension has exponentially many inequalities.

We use the numbering of the June 2021 preprint [@aprile2021extended]. Section 4 points out the lack of a polynomial hitting bound for grids. Section 5 asks about 3-sums, states Conjecture 1 on complete regular matroids, and ends with the question about general polytopes. The journal article also treats polymatroids [@aprile2022extended]. All question numbers below refer to the preprint.

## Facet rows and tree columns

Write $h(P)$ for the least number of vertices meeting every facet of $P$. Its fractional version $h_f(P)$ minimizes $\sum_v a_v$ over $a_v\ge0$ with $\sum_{v\in F}a_v\ge1$ for every facet $F$. Aprile's $h(M)$ uses only facet-defining flat inequalities of the base polytope. Including nonnegativity facets can add at most $|E(M)|$ to a cover. All graphic lower bounds below use only flat inequalities. On the cographic side we identify the dual flats explicitly.

For a vertex shore $S$ in a connected graph, let $E(S)$ consist of **every** edge with both endpoints in $S$. On a spanning-tree column $T$, the subtour inequality $x(E(S))\le |S|-1$ is tight exactly when $T[S]$ is connected. We use the following facet test. Suppose $G$ is 2-vertex-connected, $G[S]$ is 2-vertex-connected, and the nonempty complement $G-S$ is connected. Then $E(S)$ is a flat. Its restriction is a connected cycle matroid. After contracting $S$ to a single vertex $s$, deletion of $s$ leaves $G-S$ connected. Deletion of any other vertex leaves a quotient of the connected graph obtained by deleting that vertex from $G$. Parallel edges are retained in the contraction and all internal edges are removed. The contraction therefore has connected cycle matroid. Proposition 2.6 of @feichtner2004matroid makes $x(E(S))\le |S|-1$ a facet in these constructions. This uses connectivity of the **contraction**, which can hold even if the complementary shore has cut vertices.

```{prf:lemma} Incompatibility from an induced cut
:label: res-aprile-facet-hitting-cut

Let $T$ be a forest contained in $G$. If $S\cap U$ has a nonempty bipartition with no crossing edge of $G$, then $T$ cannot be tight at both $S$ and $U$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-cut)
:nonumber:

In a tree the unique path between two vertices of a connected induced subtree stays in that subtree. Tightness of both shores would keep the path between vertices on opposite sides of the cut in $S\cap U$. The Lean proof counts edges instead. The forest bound on the two cut parts gives $|T[S\cap U]|\le |S\cap U|-2$, counting edges. The bound on $S\cup U$, together with inclusion–exclusion for internal edges, precludes equality in both original inequalities.
```
```{prf:lemma} Disjoint incidence supports
:label: res-aprile-facet-hitting-packing

In a finite row–column relation, assume that every column hits at most one of $k$ specified rows. Every fractional cover of those rows has total weight at least $k$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-packing)
:nonumber:

Sum the $k$ covering constraints and exchange the order of summation. Each column's nonnegative weight occurs at most once. For an integral cover, choosing one representative per row gives an injection into the cover.
```

## Square grids and strips

On the grid of width $W$ and height $H$, index coordinates from zero. Take $3m+4\le W$ and $5b+1\le H$, with $b,m\ge1$. For each $0\le j<b$, band $j$ uses rows $5j+1,\ldots,5j+4$. Its chamber $i$, for $0\le i\le m$, uses columns $3i+1,3i+2$ throughout the band. Between chambers $i$ and $i+1$, keep two vertices in column $3i+3$. A bit chooses either the first two or last two rows of that band. Join the bands with a common two-column spine at $x=1,2$, from $y=1$ to $5b-1$. Each word in $\{0,1\}^{b\times m}$ specifies the induced shore on exactly these vertices.

```{prf:theorem} Square-grid tree rows
:label: res-aprile-facet-hitting-square

For the $n\times n$ grid, put $b=\lfloor(n-1)/5\rfloor$ and $m=\lfloor(n-4)/3\rfloor$. For $n\ge7$, every integral or fractional cover of the specified subtour rows has size or total weight at least $2^{bm}$.
```
```{prf:corollary} Six-row strips
:label: res-aprile-facet-hitting-strip

On the grid of width $3m+4$ and height six, a fractional cover of the one-band rows has mass at least $2^m$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-square) and [](#res-aprile-facet-hitting-strip)
:nonumber:

Choose a gate where two words differ. Their intersection contains no vertex in that gate column within its band. The portion of that band strictly to the right of the gate has no edge to the rest of the intersection. A separator row blocks vertical escape and the spine lies to the left. Both adjacent chambers survive. Apply [](#res-aprile-facet-hitting-cut) and [](#res-aprile-facet-hitting-packing). The square uses all $bm$ independent bits. The strip has $6(3m+4)$ vertices.
```

**Passage to facets and extension complexity.** Each chamber and the spine is a rectangle at least two vertices wide in each direction. Each chosen gate belongs to a $3\times2$ rectangle overlapping both neighboring chambers along two vertices. Deleting a vertex leaves every rectangle connected and every such overlap nonempty. The first chamber of every band meets the spine along its full width. Thus the induced shore is 2-vertex-connected. Outside it, each unused pair in a gate leads vertically to a separator row. To the right of the spine the free separator rows reach the last column. The left margin reaches row zero, and row zero reaches the last column. Vertices above, below or beyond the construction reach the same margins. Hence the complementary induced graph is connected. The ambient grid itself stays connected after deleting any one vertex, for example by its overlapping unit squares. The facet test applies.

It follows that $h_f(P_n)$ and $h(P_n)$ are both $2^{\Theta(n^2)}$. For $n\ge16$ one has $b\ge n/10$ and $m\ge n/6$. There are at most $2^{2n(n-1)}$ edge sets, which bounds the number of spanning-tree columns and hence $h(P_n)$. The six-row family likewise has an exponential separation in its number of vertices. The planar spanning-tree formulation of Williams, also proved by @aprile2021smaller, gives $\operatorname{xc}(P_n)=O(n^2)$. The connected cycle matroid has base-polytope dimension $2n(n-1)-1$ [@feichtner2004matroid], furnishing the matching lower bound. In particular the grid can be obtained by deleting edges from a complete graph on the same vertices, whose star trees give a linear hitting bound in Aprile's convention.

## A chain of graphic 3-sums

At each interface $t=0,\ldots,N$ place terminals $p_t,q_t,r_t$. Piece $i$, for $0\le i<N$, contains both end triangles, two branch vertices $u_i,v_i$, the four edges joining either branch to both $p_i,p_{i+1}$, the two rail edges $q_iq_{i+1},r_ir_{i+1}$, and the two edges from $r_i$ to the branches. Glue consecutive pieces on their shared triangle and delete that triangle. Only the first and last end triangles survive.

```{prf:lemma} Size of one piece
:label: res-aprile-facet-hitting-piece

Each copy of the one-piece simple graph has exactly 14 edges.
```
```{prf:lemma} Edge gluing on a triangle
:label: res-aprile-facet-hitting-triangles

For any $a<s<b$, the graphs of the intervals $[a,s]$ and $[s,b]$ share precisely the three edges at interface $s$. Their union with those three edges removed is the graph of $[a,b]$. Use a common set of vertex labels, with vertices outside each interval isolated.
```
```{prf:proof} of [](#res-aprile-facet-hitting-piece) and [](#res-aprile-facet-hitting-triangles)
:nonumber:

There are six end-triangle edges and eight other edges per piece. The branch and rail edges have a unique interval between consecutive interface labels. The end-triangle edges have only their single interface label. This partitions all surviving edges and identifies the common ones.
```

These are standard binary matroid 3-sums [@seymour1980decomposition]. Each input has at least seven edges. The interface is a circuit and contains no cocircuit of either input. Indeed, deleting the three interface edges leaves the other end triangle, the two rails, the diamond chain and all the branch-to-rail attachments connected on the nonisolated vertices. Both inputs, including every prefix, have connected cycle matroids. Start with the cycle along one branch of every diamond and the $q$-rail, closed through the two end triangles. Add each other branch as an ear between neighboring $p$'s. Add the $r$-rail, using the two edges from its ends to the end $p$'s, as another ear. This gives a spanning 2-connected subgraph.

```{prf:theorem} Binary cycles of a deleted-triangle segment
:label: res-aprile-facet-hitting-cycles

At every internal interface the binary cycle space of the joined segment consists exactly of the sums of input cycles with equal restrictions to their common triangle.
```
```{prf:proof} of [](#res-aprile-facet-hitting-cycles)
:nonumber:

An even subgraph of the glued graph restricts to edge sets with identical odd-degree boundary on the three interface vertices. This boundary is empty or has two vertices. In each input add the same empty set or the triangle edge on those two vertices. This produces two cycles in the binary cycle spaces whose symmetric difference is the original even subgraph. Conversely, a symmetric difference cancelling the common triangle has even degree everywhere. Thus the actual cycle matroid of the graph realizes the standard deleted-triangle sum.
```

```{prf:lemma} No input cocircuit in the shared triangle
:label: res-aprile-facet-hitting-cocircuit

If a vertex bipartition of an input segment cuts only edges of one end triangle, it cuts none of its edges.
```
```{prf:proof} of [](#res-aprile-facet-hitting-cocircuit)
:nonumber:

The two rails transmit the colors of their vertices to the opposite end triangle, where the colors agree. A branch incident with the first terminal of the deleted triangle connects it to the third rail. All three terminals have the same color. Every bond is an edge cut, giving the cocircuit condition for the graphic matroid.
```

```{prf:lemma} The selected chain graph is a cycle
:label: res-aprile-facet-hitting-shore-cycle

For any branch word on $N$ pieces, the induced graph on the selected vertices is isomorphic to the cycle graph on $3N+2$ vertices.
```
```{prf:proof} of [](#res-aprile-facet-hitting-shore-cycle)
:nonumber:

Number the vertices around the cycle. Give $p_i$ position $2i$, its selected branch position $2i+1$ when $i<N$, and $q_i$ position $3N+1-i$. The listed edges join consecutive positions, including the edge back to zero. The graph definition excludes all other pairs.
```
```{prf:lemma} Connected complement of a chain shore
:label: res-aprile-facet-hitting-shore-complement

The induced graph on all unselected vertices is connected for every word.
```
```{prf:proof} of [](#res-aprile-facet-hitting-shore-complement)
:nonumber:

The $r$-rail is a path through the unselected terminals. Every unselected branch is adjacent to $r_i$ in its own piece.
```

```{prf:theorem} Parity-coded tree rows
:label: res-aprile-facet-hitting-chain

For $N=m+1$ pieces the parity-coded rows of the chain have fractional covering number at least $2^m$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-chain)
:nonumber:

Keep all $p$'s, all $q$'s, and exactly one of $u_i,v_i$ per piece. The induced shore is the cycle from the ear construction. Its complement is the $r$-rail with the unselected branches attached. The two end triangles contribute only the end edges $p_0q_0,p_Nq_N$ inside the shore. Each word therefore gives a flacet. Append a parity bit to an arbitrary word of length $m$. Distinct resulting words differ at least twice. If they differ at $i<j$, then the common $p$'s with $i<t\le j$ and the surviving common branches strictly between the gaps are cut off. The $q$-rail witnesses the other side. Apply the packing bound.
```
```{prf:lemma} Unbounded one-step excess
:label: res-aprile-facet-hitting-step

If a real sequence satisfies $H_k\ge 2^k$ for every $k$, then for any constants $B,D$ some $k$ satisfies $H_{k+1}>H_k+B+D$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-step)
:nonumber:

The reverse inequalities at every step imply $H_m\le H_0+m(B+D)$ by induction, contradicting the exponential lower bound. In the chain take $H_k$ to be the hitting number after $k+1$ pieces. A fresh piece has hitting number at most $B=2^{14}$, its number of possible edge subsets. The same bound holds fractionally. Applying the argument separately gives arbitrarily large excess over the sum of the two input hitting numbers for each parameter, even when one input always has fourteen edges. It also applies to the flacet-only convention.
```

## Complete regular matroids

Let $L=3m+4$, with $m\ge1$, and start with the torus $H=C_L\square C_6$. Replace every point by a four-cycle, with ports in cyclic order east, north, west, south. Each original edge joins the two facing ports. Denote the resulting graph by $K$.

```{prf:lemma} Counts of the port graph
:label: res-aprile-facet-hitting-counts

The graph $K$ has $24L$ vertices and $36L$ edges. Thus $|E(K)|+1-|V(K)|=36m+49$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-counts)
:nonumber:

There are $6L$ grid points, four ports per point and three edges incident to each port. Use the degree-sum formula.
```
```{prf:theorem} Lifted tree rows
:label: res-aprile-facet-hitting-ports

Lift each of the one-band shores to all four ports above each selected point. The fractional covering mass of the corresponding tree subtours of $K$ is at least $2^m$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-ports)
:nonumber:

Every selected point is strictly inside the rectangular chart $0\le x<L,\ 0\le y<6$. Within that chart, an edge between selected ports either projects to one point or to adjacent points of the rectangle. The two witnesses and the common-shore cut pull back along the projection. Both lower bounds now follow from the same counting argument.
```

The complementary base points are connected on the torus by the margins and the free rows. The corresponding port graph is connected because each fiber is a cycle. The selected chart is 2-vertex-connected. Deleting one port from its lift leaves its own fiber connected and removes at most one inter-fiber edge. The selected chart is bridgeless, so the lifted shore remains connected. The contraction condition follows from the facet test once we verify the connectivity of $K$.

**Maximality.** The torus $H$ has no cut of size below four. A partly selected row or column of a cycle contributes at least two boundary edges. If both kinds occur we get four; if all rows, or all columns, are constant on their cycles, a nontrivial cut contains two whole groups of parallel-direction edges. Also $H-v$ is connected and bridgeless for every vertex $v$. The intact rows and columns form a connected network and every remaining point attaches to it. Each surviving edge belongs to one of its two incident unit squares avoiding $v$.

The graph $K$ is 3-vertex-connected. If up to two deleted ports lie in different fibers, all residual fibers are connected and at most two base edges have been lost. If both are in one fiber over $v$, the intact fibers over $H-v$ are connected and each surviving port over $v$ has its own external edge into them. Nonplanarity follows because $H$ is a minor of $K$, and the simple triangle-free graph $H$ has $2|V(H)|$ edges, exceeding the planar bound $2|V(H)|-4$.

In an edge cut of $K$ of size at most three, at most one fiber can be split, since a partially selected four-cycle contributes at least two internal boundary edges. If no fiber splits, a nontrivial cut has at least four edges by the cut bound for $H$. If just the fiber at $v$ splits and intact fibers occur on both sides, $H-v$ contributes at least two more edges by bridgelessness. Otherwise one shore consists of $t$ ports in the split fiber. Its boundary has at least $2+t$ edges. Hence every cut of size at most three is the star of a single vertex.

Lemma 4 of @danilov1999maximal now applies to this nonplanar, strongly 3-connected cubic graph. Its cographic unimodular system is a component, hence maximal among unimodular systems of its rank. In a basis representation $[I\mid A]$ unimodularity is equivalent to total unimodularity. Identity columns complete any square minor to a full-rank minor. Thus adding a nonzero nonparallel column while retaining total unimodularity would contradict maximality, precisely Aprile's completeness requirement. The cut argument supplies the irreducibility hypothesis in the criterion.

```{prf:lemma} Tight rank rows under duality
:label: res-aprile-facet-hitting-dual

For a base $B$ and $X\subseteq E$ in a finite matroid, $|B\cap X|=r_M(X)$ holds if and only if $|(E\setminus B)\cap(E\setminus X)|=r_{M^*}(E\setminus X)$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-dual)
:nonumber:

The independent intersection is a basis of the restriction exactly at full rank. Complementing a basis interchanges the two restriction-basis conditions. Equivalently, apply $r_{M^*}(E\setminus X)=|E\setminus X|-r_M(E)+r_M(X)$.
```

Consequently the complete regular matroid $M^*(K)$ has rank $r=36m+49$ and $h_f,h\ge 2^m$. The affine map $x\mapsto\mathbf 1-x$ takes the graphic facet on $X$ to the dual rank facet on $E\setminus X$. The latter set is a dual flat because the graphic restriction to $X$ has no coloops. This gives the exponential lower bound even under Conjecture 1's convention. The graphic and cographic base polytopes have the same extension complexity. Each torus column contains 24 ports. Bags containing column zero and two consecutive columns cover all edges, including the wraparound, and give a path decomposition of width at most 71. Spanning trees are definable by a fixed edge-set formula asserting connectedness and acyclicity. Applying the bounded-treewidth formulation of @kolman2020extension gives $O(|V(K)|)$ inequalities. Equivalently one may apply the vertex-set version to the incidence graph, adding a leaf bag containing an edge-vertex and its two ends. Connectedness of the cycle matroid gives dimension $|E(K)|-1$. Thus $\operatorname{xc}(B(M^*(K)))=\Theta(r)$.

## A pyramid with large extension complexity

For a polytope $Q=\operatorname{conv} X$ with nonempty base, take $P=\operatorname{conv}((X,0)\cup\{(0,1)\})$. For a finite generating set, a supporting affine slack defines its zero row, and the maximal proper such rows give the facets. This description works in the affine hull.

```{prf:theorem} Two generators hit a pyramid
:label: res-aprile-facet-hitting-two

For a nonempty finite base, the apex and any one base generator hit every maximal proper exposed row. Every set of generators meeting all those rows has size at least two. In particular $h(P)=2$ when the base generators are vertices.
```
```{prf:proof} of [](#res-aprile-facet-hitting-two)
:nonumber:

A facet missing the apex is contained in the base, itself a proper exposed row, and hence equals the base. For the lower bound, fix an index $v$. Among proper zero rows missing $v$, choose an inclusion-maximal one, defined by a nonnegative affine slack $f$. The constant slack one supplies a starting row. If it were contained in a larger proper zero row defined by $g$ that includes $v$, put $t=\min_{g(x)>0} f(x)/g(x)$. Then $f-tg$ is nonnegative everywhere, is still positive at $v$, and vanishes at a new generator while preserving the old zeros. Hence the chosen row was already a facet. Every generator misses some facet.
```
```{prf:theorem} 0/1 pyramids with exponential linear extension complexity
:label: res-aprile-facet-hitting-pyramid

For $64n<2^n$ there is a finite set of distinct 0/1 points in $n$ coordinates whose pyramid has hitting number two and LP extension complexity at least $s$ for every integer $s\ge0$ with $64ns^4<2^n$.
```
```{prf:proof} of [](#res-aprile-facet-hitting-pyramid)
:nonumber:

The new height coordinate preserves the 0/1 property. Every distinct 0/1 generator is a vertex, exposed by the signed sum of coordinates agreeing with it. In any extension, impose the free equation that the projected height is zero and project away that coordinate. This recovers $Q$ with the same inequalities. Thus $\operatorname{xc}(P)\ge\operatorname{xc}(Q)$. The formal bound uses the explicit 0/1 counting theorem of the existing Briët–Dadush–Pokutta entry [@briet2015existence]. Rothvoß's stronger LP bound $2^{(1-o(1))n/2}$ gives the same qualitative separation directly [@rothvoss2013some]. The dimension is at most $n+1$, so exponential growth also holds in intrinsic dimension along the family. This answers the last question in the preprint for unrestricted polytopes.
```

```{prf:proposition} The fractional optimum of a pyramid incidence table
:label: res-aprile-facet-hitting-fractional-pyramid

If a finite base incidence relation has attained fractional optimum $H\ge1$, adjoining the apex and base facet gives attained optimum $2-1/H$.
```

```{prf:proof} of [](#res-aprile-facet-hitting-fractional-pyramid)
:nonumber:

For a positive-dimensional base write $H=h_f(Q)$. For a normalized probability on the base vertices, the best possible minimum facet mass is $1/H$, by scaling the fractional covering LP. Give the base total mass $B\ge1$. The least apex mass compatible with all side facets is then $\max(0,1-B/H)$. Since $H\ge1$, the total is minimized at $B=1$, so $h_f(P)=2-1/H$. This applies to the full side-facet and base-facet incidence of the geometric pyramid.
```

## Formalization and sources

The declarations above use actual simple graphs and spanning-tree columns. The square and strip, the parity-coded graph and the expanded torus are defined for arbitrary sizes in Lean. The mathematical arguments from graphic flacets to the three graph conclusions use the cited facet criterion and the connectivity proofs on this page. For the chain, the formalization also proves the binary cycle-space identity, the exclusion of a cocircuit in the shared triangle, the induced cycle isomorphism and connectedness of the complement. The torus small-cut and maximality arguments and the three graph extension-complexity estimates are paper proofs. The pyramid theorem uses the geometric extension complexity from the archive and proves both the hitting and complexity assertions. The fractional identity is formalized for the pyramid incidence table.

The formalization uses the forest edge bound and incidence formula from the extended-formulations core, the zero-slack definition from spanning-tree-min-split, and the subset objective inequality from spanning-tree-symmetric-ef. The square uses the planar-Steiner grid, and the height-zero slice uses that entry's convex-hull section lemma and the core's face-projection theorem. Mathlib supplies the dual-basis and finite-rank equivalences. Results on Cartesian-product additivity and asymmetric formulations for complete graphs are separate questions.

```{literalinclude} ../../lean/Lemmata/AprileFacetHitting/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/aprile-facet-hitting.md
```
