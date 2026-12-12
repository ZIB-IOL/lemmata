---
title: Nearly logarithmic communication for clique versus stable set
---

```{include} ../_generated/provenance/clique-stable-set.md
```

:::{note}
This entry formalizes the main results of the accompanying manuscript *Nearly Logarithmic
Communication for Clique versus Stable Set on Perfect Graphs* by Nico Pelleriti and Sebastian
Pokutta: the communication bound and the exact extended formulations for perfect graphs
([](#thm-clique-stable-set-near)), the passage from a protocol to inequalities
([](#thm-clique-stable-set-projection)) and the protocol for graphs without induced $C_5$,
$C_7$ or $\overline{C_7}$ ([](#thm-clique-stable-set-cycles)). The formal proof of
[](#thm-clique-stable-set-near) builds the first lists and controls the discounted weights
differently from the manuscript, with different constants. The prediction protocol for
forbidden induced graphs is from their companion manuscript *Clique versus Stable Set on
$H$-Free Graphs and Extended Formulations for Perfect Graphs*. The manuscript will be
submitted to arXiv shortly; its arXiv identifier will be added here once it is available.
:::

Alice and Bob know a finite simple graph $G$ on $n$ vertices. Alice privately holds a clique
$K$ and Bob a stable set $S$. They must decide whether $K\cap S$ is empty. It contains at most
one vertex: two common vertices would have to be both adjacent and nonadjacent.

A message may use only the public graph, earlier messages and the sender's own input. We count
the maximum number of bits sent. Local computation is free. The protocol of
@yannakakis1991expressing uses $O(\log^2 n)$ bits on every graph. We give a stronger bound on
perfect graphs, then a different protocol for graphs missing any fixed induced subgraph.

```{prf:definition} Perfect graph
:label: def-clique-stable-set-perfect

A graph is perfect if, for every natural number $k$, each induced subgraph with no clique
larger than $k$ admits a proper coloring with at most $k$ colors.
```

```{prf:theorem} Nearly logarithmic communication and exact extensions
:label: thm-clique-stable-set-near

Let $L=1+\lfloor\log_2 n\rfloor$ (take $L=1$ for $n=0$) and $J=1+\lfloor\log_2 L\rfloor$.
There is a single integer $C$ such that for every perfect graph $G$ the players can decide
disjointness deterministically with at most $CLJ^2$ bits, and
$$
\operatorname{xc}(\operatorname{STAB}(G))\le n+2^{CLJ^2},\qquad
\operatorname{xc}(\operatorname{STAB}(G))\le n^{CJ^2}\quad(n\ge2).
$$
```

Here $\operatorname{STAB}(G)$ is the convex hull of stable-set incidence vectors. Its extension
complexity $\operatorname{xc}$ counts the fewest inequalities in a linear system projecting
exactly onto that polytope. Equations are free. The exponent in the second bound still grows
with $n$. Whether a polynomial number of inequalities always suffices remains open.

## What the players send

Start with the last step. Suppose the players have two public lists of sets that together
cover all remaining candidates for a common vertex.

1. **Alice's list** consists of stable sets in $G$. For each one, Alice sends its unique vertex
   in $K$, or an empty symbol if there is none. For a name, Bob replies whether it belongs to $S$.
2. **Bob's list** consists of cliques in $G$. Bob sends the unique vertex in $S$, if any, and
   Alice checks membership in $K$. With no vertex, he sends the empty symbol.
3. **Both** stop on the first yes. If there is none, they report disjointness.

The sets on Bob's list are stable sets in the complement $\overline G$, where $S$ is a clique.
This lets us use the same construction twice: in $G$ for Alice and in $\overline G$ for Bob.
If $G$ is perfect then so is its complement [@lovasz1972normal].

### Try a transcript

Choose **Match**, **Disjoint** or **Restart a run**, or select any legal private inputs.
Use **Next** to see a message or a public computation. The controls show both inputs to you,
not to the players. The graph shows the candidates left by the messages so far.

```{anywidget} ./widgets/protocol.mjs
:css: ./widgets/protocol.css
{}
```

This six-vertex illustration uses two deletion tests, then supplies two small lists per player
to demonstrate the merge below. It does not run the general construction at its very large
constants. Positions use two bits (`00` means no change); names use three (`000` means no
vertex). A membership reply costs one bit. These are example encodings, not lower bounds.

## Constructing the lists

The public candidate set $V$ always contains $K\cap S$. Start with every vertex and unit weights.
A recursive call can have arbitrary nonnegative weights $w$; write $W=\sum_{v\in V}w(v)$.
A set on Alice's or Bob's list may still contain edges in the corresponding graph $F$.
It is **$p$-sparse** if each of its vertices has neighbors in that set of total weight at
most $pW$. We use the weight of all candidates at the start of the call, not the weight of the set.

A **stage** leaves candidates $U\subseteq V$ containing every possible common vertex and two
public lists of at most $m$ sets each, all $2^{-e}$-sparse in their respective graphs. Count the
occurrences of $v$ across both lists, with repetitions, as $f(v)$. The second guarantee is
$$
\sum_{v\in U}w(v)2^{-af(v)}\le W2^{-t}.
$$
Each occurrence divides a weight by $2^a$. The exponent $t$ measures the total reduction and
$e$ bounds the weight of neighbors. At $W=0$ keep all candidates and use empty lists.
With unit weights, $t\ge L$ forces every remaining vertex to occur, since an uncovered vertex
would contribute one to a sum below one. At $e\ge L$ an edge would give a vertex degree at
least one, contradicting $n2^{-e}<1$. We can then run the final tests.

### Starting a list

A cycle $C_j$ of odd length $j\ge5$ has clique number two and chromatic number three.
Thus neither a perfect graph nor its complement contains one as an induced subgraph.
The following structural result supplies the first public choices.

```{prf:lemma} A deletion or a sparse set
:label: lem-clique-stable-set-alternative

There is an absolute $0<c\le1$ with the following property. Suppose $G$ has no induced
$C_5,C_7$ or $\overline{C_7}$. For any finite candidate set with nonnegative real weights
of total $W>0$ and any $r\ge1$, one of $G,\overline G$ contains either

- disjoint candidate sets $A,B$ of weights at least $cW,cW/r^5$, respectively, with no edges between them; or
- a $1/r$-sparse candidate set of weight at least $cW$.
```

**For a pair**, Alice tests whether $K$ misses $A$ if the pair is in $G$; Bob tests whether
$S$ misses $A$ if it is in $\overline G$. Delete $A$ if yes, $B$ if no: a clique cannot meet
both sides. Deleting $B$ may save little. Both players therefore simulate a run that always
deletes $B$, up to the next sparse set or stopping point. Each sends the first position where
their test would instead delete $A$, or a symbol for none. Execute up to and including the
earlier change and restart. With two empty reports execute the whole run.

**For a sparse set**, record a sufficiently heavy part on the appropriate list and halve
its current weights. This is a public calculation. It does not rule out any common vertex.
Repeated reductions of this kind supply the starting lists; the proof below explains the
weight cutoff and how to obtain the required degree bound.

The manuscript starts the lists more simply, without runs. A fixed-density version of the
lemma needs only the excluded five-cycle. It gives either two anticomplete sets of constant
weight, or a set of constant weight in which every vertex has neighbors of weight at most a
small fraction of the weight of that set. In the first case one bit rules out a side. In the
second case one index from the high-degree cover of the merge below makes the set sparse at
any threshold, and the indicated member is only a small part of the set. `Weighted.Rodl`
formalizes a variant without pure pairs; the formal proof below uses the lemma above.

### Combining two calls

1. **Both** run one stage. On the remaining vertices run a second copy, using the first
   stage's discounted weights. Concatenate Alice's two lists and Bob's two lists separately.
   Return to the *original* weights for the rest of the merge.
2. **Both** reassign occurrences to at most $m$ sets per player, using the rule below. The new
   sets may temporarily admit too much neighbor weight. Keep only the vertices meeting the
   new degree bound in each set.
3. **Alice** in $G$ and **Bob** in $\overline G$ each send an index for a cover of the omitted
   high-degree vertices of their input. This selects a set from a public family. Both players
   can now rule out high-degree vertices outside that player's selected cover. A shortfall in the number
   of occurrences alone never justifies deleting a candidate.

```{prf:definition} Requested occurrences
:label: def-clique-stable-set-demand

For each player separately, if $v$ occurs $j$ times in that player's concatenated list,
request $\lfloor j/2\rfloor$ occurrences of $v$ on the new list.
```

Five occurrences on Alice's list and three on Bob's give requests of two and one. Each
new occurrence divides the weight by $2^{2a}$ instead of $2^a$. Meeting both requests exactly
replaces an exponent $8a$ by $6a$. The challenge is to meet the requests for many vertices
*simultaneously*, not to pair consecutive sets.

## Why the protocol works

The main steps below follow the formal proof. It bounds the discount of any one vertex by
counting all available positions, and it starts the lists with
[](#lem-clique-stable-set-alternative). The manuscript instead floors the discounted weights
in each second call at a $2^{-t}$ fraction of the original weights, and it starts the lists as
sketched in the last paragraph of *Starting a list*. The two versions have different numerical
constants.

```{prf:proof} of [](#lem-clique-stable-set-alternative)
:nonumber:

**Proof outline.** First use exclusion of an induced five-cycle to obtain a set of constant
relative weight and small maximum weighted degree in one of the two graphs
(`Weighted.Rodl`). In that graph consider induced paths $x,y,z$. The neighbors of $x$ adjacent
to neither $y$ nor $z$ have no edges to the analogous neighbors of $z$: an edge would close
an induced five-cycle. If both sets are large, choose subsets $P,Q$, one from each side. Among vertices with no
neighbor on the path, those adjacent to $P$ but not $Q$ have no edges to those adjacent to
$Q$ but not $P$: such an edge would close an induced seven-cycle. Counting edges outside
these neighborhoods gives a sparse set unless a suitable pair already exists (`Weighted.Shadows`).

Otherwise, fixing the three middle vertices of an induced five-vertex path leaves little
weight for at least one endpoint. An upper bound on the weighted path count forces two large
sets of small cross degree. Indeed, without such a pair one can grow five layers by moving all
as-yet unused neighbors of selected vertices to the next layer. Tracing predecessors gives
induced paths, since no selected vertex is adjacent to a later layer beyond the next. The
quantitative count is in `Weighted.Layers` and `Weighted.Paths`. Applying the cut twice gives
three sets. Either one has enough vertices of small internal degree or every two-edge path
across the three high-degree parts closes to a triangle. In the latter case, growing a
neighborhood in one part leaves an anticomplete pair (`Weighted.Triangles`).
```

```{prf:lemma} Two calls at the same list length
:label: lem-clique-stable-set-merge

Let $G$ be perfect. For nonnegative integer parameters assume
$k\ge8$, $m\le k$, $am\le4k$, $t\le3k$, $t'+2a+1\le2t$ and $e'\ge8k$.
If a stage with parameters $(m,a,t,e=256k)$ costs at most $T$ bits, then a stage with
$(m,2a,t',e')$ costs at most $2T+46me'$ bits.
```

```{prf:proof} of [](#lem-clique-stable-set-merge)
:nonumber:

**Two weights.** Each call reduces the discounted total by a factor of at least $2^t$, leaving at most $W2^{-2t}$ after two calls.
The first call has at most $2m$ positions across its lists, so each remaining vertex weighs
at least $2^{-2am}$ times its original weight in the second call. Thus in *original* weights,
even the second lists have maximum internal neighbor weight at most
$2^{2am-256k}W\le2^{-128k}W$. Assume $W>0$ and divide weights by $W$ below.

**Reassigning occurrences.** Put $D=2^{8k}$ and $p=1/D$. Mark edges whose ends occur together
in an old set in its corresponding graph. The marked neighbors of any vertex have mass at most
$4m2^{-128k}$ across both graphs. On a sample avoiding marked pairs, every clique in the
sampled graph meets any old set for that graph at most once. Its total request is therefore
at most $2m/2=m$. The full induced graph on the distinct sampled candidates is perfect; we
do not delete the marked edges to get a new graph. Replace each sampled candidate by a clique of copies, one per requested color. This preserves
perfection [@lovasz1972normal] and the clique number is at most $m$. A proper coloring thus
gives each sampled vertex its requested number of distinct colors, with disjoint colors at
adjacent vertices.

Here is how a sample yields sets on the whole candidate set. Start with $m$ copies of the
remaining vertices as possible color classes. In each class retain for the output its vertices
of internal neighbor mass at most $p$. A vertex is deficient if it has fewer retained memberships
than requested. Until the deficient mass is at most $p$, draw independently from the original
distribution. On a deficient draw, branch over classes containing the vertex where it is not
retained, removing its neighbors from **one** such class. This adapts the coloring test of
@alon2002testing. A multicoloring of the entire sample preserves a branch: at least one assigned
color is not yet retained, and removing neighbors there cannot remove any assigned membership.

Each change reduces total class mass by more than $p$, so there are at most $mD$ changes on a branch.
Give an unfinished branch with $j$ changes weight $2^{-(m+1)j}$. Its children on a change have
at most half its weight in total. The expected unfinished weight shrinks by a factor at most
$1-p/2$ per draw. At $M=4D((m+1)mD+1)$ draws, the probability of any surviving unfinished
branch is at most $2^{(m+1)mD}(1-p/2)^M\le1/4$. The probability of a marked pair is at most
$M^2\cdot4m2^{-128k}\le1/4$. A successful list thus exists for each graph. Fix the first such
list in a public order; the players need no random bits. Lean compares the two weighted counts
of ordered samples directly (`Multi.Sample`, `Multi.Slots`).

**Reducing the neighbor bound.** In each new set call a vertex high if its internal neighbor
mass exceeds $q=2^{-e'}$. A public family of at most $2^{23e'}$ sets of mass at most $24p$
can cover the high part of any one clique with a single member. At most $q^{-2}$ centers cover
all but mass $q$ of the high vertices by their neighborhoods: while uncovered mass exceeds $q$,
averaging gives a center covering more than $q^2$. Once a center adjacent to a clique vertex
is fixed, any other center adjacent to the clique is at distance at most three. At each of the
three distances two neighborhood choices and one group of remaining vertices suffice. The
separation of these groups follows from parity: paths of lengths three and four between the
same endpoints cannot both complete a fixed path to induced cycles of length at least four in
a perfect graph. The detailed construction is in `Iterated.Parity`, `Iterated.Boundary` and
`Iterated.High`. It uses at most twelve pieces, each of mass at most $2p$ after restriction to
high vertices (`Multi.High`).

The union of the selected covers for one player costs at most $23me'$ bits to specify. Both
covers and both deficient sets have combined mass at most $(2+48m)p\le2^{-2t}$. Outside them
the new total count $f'$ satisfies $2f'\ge f-2$, losing at most one old occurrence per player.
Counting the exceptional mass in full, the final discounted fraction is at most
$2^{2a-2t}+2^{-2t}\le2^{-t'}$.
```

### From the first lists to the bit bound

```{prf:proof} of [](#thm-clique-stable-set-near)
:nonumber:

**Initial stage.** Here are the ingredients of `Multi.Seed`. In a basic reduction let $W_0$
be the starting weight and $W_1$ the current weight. From a sparse set of current weight at
least $cW_1$, record only vertices whose current weight is at least $cW_1/(2W_0)$ times their
starting weight. This retains at least $cW_1/2$ and bounds internal neighbor weight in the
starting units by $2W_0/(cr)$. Halving the retained weights or deleting $A$ reduces the current
weight by a constant fraction. Long sequences of deletions of $B$ need only the two positions
described above.

At a fixed reduction factor, this leaves a bounded number of sets and an exceptional part of
small weight. `Iterated.Log` bounds the number of successive neighborhood restrictions needed.
For each chosen vertex, remove the sets containing it. Any neighbor losing an occurrence lies
in their union of internal neighborhoods, which has small total weight. `Iterated.Depth` applies the three-distance construction recursively
to these neighborhoods. For an absolute $h_0$, the result is at most $h_0$ sets in total at any
sufficiently large degree exponent $e$, costing $O(e)$ bits and missing at most $1/16$ of the
starting weight of the call. Missing vertices are kept as candidates.

Take the least $d$ with $(d+1)2^d\ge L$, put $h=d+1$ and $m=8h_0h$. Repeat this fixed reduction
$8h$ times with $e=260m$, dividing weights by $16$ per occurrence. Each repetition leaves at most
$1/16+1/16=1/8$ of its input weight after discounts. Since there are at most $m$ positions in
all, converting back to the original weights loses at most $4m$ in the degree exponent. We have
$a_0=4$, $t_0=24h$, $e_0=256m$ and cost $O(m^2)$.

**Recursion.** Set $k_i=m2^i$, $a_i=4\cdot2^i$, $t_i=(24h-12i)2^i$ and $e_i=256k_i$.
These satisfy [](#lem-clique-stable-set-merge) at each step from $i$ to $i+1$ for $i<d$.
The cost satisfies $T_{i+1}\le2T_i+46me_{i+1}$. Dividing by $2^{i+1}$ and summing gives
$T_d=O((d+1)m^22^d)$. Both $t_d,e_d\ge L$, so at most $2m(L+2)$ further bits suffice for
the final tests. Minimality gives $L\le h2^d\le4L$ and $h\le2J$. The total is $O(LJ^2)$.

**Extension.** Apply [](#thm-clique-stable-set-projection) below. If $ALJ^2$ bits suffice,
then for $n\ge2$ we have $L\le2\log_2 n$ and $n+2^{ALJ^2}\le n^{(2A+2)J^2}$. Taking
$C=2A+2$ gives all three inequalities with the same constant.
```

## Without perfect coloring

```{prf:theorem} Three excluded induced cycles
:label: thm-clique-stable-set-cycles

For some absolute integer $A$, every graph with no induced $C_5,C_7$ or $\overline{C_7}$ admits
a deterministic protocol using at most $As^3$ bits, where
$s=1+\lfloor\sqrt{\lfloor\log_2 n\rfloor}\rfloor$ (take $s=1$ for $n=0$).
```

```{prf:proof} of [](#thm-clique-stable-set-cycles)
:nonumber:

Start a round with $N$ unit-weight candidates. Apply [](#lem-clique-stable-set-alternative)
with $r=2^{\gamma s}$ for a sufficiently large absolute $\gamma$. Use the cutoff above and stop when
the total weight is at most $N2^{-4s}$. There are $O(s)$ halvings of sets or deletions of $A$ and at most $2^{O(s)}$
consecutive small-side deletions, so the indices cost $O(s^2)$ bits. Fewer than $2s$ occurrences
leave a vertex with weight greater than $2^{-2s}$, accounting for at most $N2^{-2s}$ vertices.
Keep these. Each other candidate has at least $s$ occurrences on one player's list.

Each player repeatedly names a vertex of their input in at least $s$ remaining sets on their
list. After a negative reply, retain as possibilities its neighbors within those sets in the
corresponding graph, then remove the sets containing the name. A common vertex losing an
occurrence is among those neighbors. This uses only $O(1)$ names, since each removes at least
$s$ of $O(s)$ sets. Each set has internal degree at most $2N/(cr)$. Taking $\gamma$ large enough,
the retained neighbors and the low-count candidates together number at most $N2^{-s}$.
Now $n<2^{s^2}$, so $O(s)$ rounds of $O(s^2)$ bits suffice.
```

The stronger merge needs more than an excluded five-cycle. On the seven-cycle with unit
weights and one request per vertex, every clique needs at most two colors. But each
$1/8$-sparse set is stable, and two stable sets cannot cover this cycle. Even allowing an
uncovered fraction of $1/8$ does not help: one vertex already weighs $1/7$ of the total. This obstructs the coloring argument, not every possible protocol.

## A separate prediction protocol for forbidden induced graphs

```{prf:definition} Bit budget
:label: def-clique-stable-set-budget

Use $L,J$ as in [](#thm-clique-stable-set-near), set $J_0=J-1$, and put
$$
b(n)=\left\lfloor\frac{44(8+64\cdot 10^{22}) L^2}{J_0+1}\right\rfloor.
$$
The large constant allows one formula for all sizes.
```

```{prf:theorem} No induced five-cycle
:label: thm-clique-stable-set-pentagon

If $G$ has no induced $C_5$, the players can decide disjointness deterministically with at most
$b(n)$ bits.
```

```{prf:corollary} Communication by predictions on perfect graphs
:label: cor-clique-stable-set-perfect

Every perfect graph admits a deterministic protocol using at most $b(n)$ bits.
```

```{prf:proof} of [](#cor-clique-stable-set-perfect)
:nonumber:

A five-cycle has clique number two and needs three colors. Apply [](#thm-clique-stable-set-pentagon).
```

### Why a short sequence works

A vertex $x$ of Alice's clique tests adjacency: any common vertex other than $x$ must see $x$.
Bob tests nonadjacency in the same way. Naming a vertex costs up to $L$ bits. Instead, the players
first describe a prediction of each test. A miss can then discard candidates without either player
paying for a name. The key is to arrange that **every** hit leaves many ways to continue, until
the predicted intersection is small.

```{figure} ./images/pentagon.svg
:name: fig-clique-stable-set-pentagon
:alt: The upper triangle of a pentagon's adjacency table has columns E, NE, NNE, and ENNE. For the last column the players act in order Alice, Bob, Bob, Alice.
:width: 100%

Read each column from top to bottom. Row $i$ records whether the new position must see position $i$
($\mathsf E$) or miss it ($\mathsf N$). A column specifies who sends each test, not which vertices they hold.
```

```{prf:proof} of [](#thm-clique-stable-set-pentagon)
:nonumber:

**Predictions.** Suppose the public candidate set $V$ contains every common vertex and has size
$m>0$. Fix an integer $r\ge10$ and put $D=r^{20}$. For either family of true tests
$A_{\mathsf E}(x)=N_G(x)\cap V$ or $A_{\mathsf N}(x)=V\setminus N_G(x)$, construct predictions
$P(x)$ with
$$
|A(x)\setminus P(x)|\le m/r,\qquad
\sum_{x\in X}|P(x)\cap Y|\le r\sum_{x\in X}|A(x)\cap Y|+m^2/D
$$
for every row $x\in V$ and all $X,Y\subseteq V$. Start each row at $V$. If the second inequality
fails, remove $Y$ from every row $x\in X$ with $|P(x)\cap Y|>r|A(x)\cap Y|$. The positive excesses
sum to more than $m^2/D$, so at most $D$ such steps are possible. In each changed row fewer than
a $1/r$ fraction of the entries just removed were true. Deletions in one row are disjoint, giving
the first inequality. With a fixed public choice of violating rectangle, a $D$-bit mask of the
steps affecting a row determines its prediction.

**Counting.** Count ordered tuples in $V^5$ that pass the ten predictions of the pentagon: for
$i<j$, the vertex at position $j$ must belong to the predicted row of position $i$ of the indicated
type. Allow repetitions. Change one prediction at a time to the true test. Fixing the other three
vertices leaves a rectangle of choices for positions $i,j$ under the other nine tests, since none
of them couples those two positions. Thus the old count is at most $r$ times the new count plus
$m^5/D$. At the end the count is zero: consecutive positions are distinct, and nonconsecutive ones
have different adjacencies to a third position. A true tuple would induce a pentagon. Hence there
are at most $10r^{10}m^5/D<(m/(2r))^5$ predicted tuples.

**Choosing a sequence.** The empty sequence succeeds from $W\subseteq V$ if $|W|\le m/r$.
A sequence starting with type $a$ succeeds if at least $m/(8r)$ vertices $x$ in **all of** $V$
make its suffix succeed from $W\cap P_a(x)$. Suppose every column of
[](#fig-clique-stable-set-pentagon) fails from $V$. Fill the positions in order, keeping for each
future position the set passing all predictions so far. Maintain that its remaining sequence fails
from that set. At the current position the remaining sequence is empty, so more than $m/r$ choices
are available. For each later position fewer than $m/(8r)$ choices would make its suffix succeed.
Avoid all of them. There are more than $m/(2r)$ choices at every step, contradicting the tuple count.

**Playing the sequence.** Start at $W=V$ with a successful column. At each test both players know
the set $T$ of choices that make the suffix succeed. If the sender has no vertex in $T$, one bit
suffices to restart from $V\setminus T$; ignore all tentative predictions. Otherwise send a hit
bit and the label of such a vertex $x$, retain its name privately, and intersect $W$ with $P_a(x)$.
After all hits, reveal the at most four names and check membership in the other input. A common name
ends the game. If none is common, every common vertex passes every true test. Keep $W$ and restore
$A_a(x)\setminus P_a(x)$ for every test; at most $5m/r$ candidates remain. Restart. An empty set
certifies disjointness.

**Cost.** End a round starting with $M$ candidates when the answer is known or at most $5M/r$
remain. Before then a miss removes at least $m/(8r)>M/(8r^2)$ candidates. There are at most
$8r^2$ attempts, including a possible completion. Names are paid for only once. Set
$k=\lfloor J_0/22\rfloor$ and $r=10\cdot 2^k$. One round costs at most
$32r^2(D+1)+4(L+1)\le(8+64\cdot10^{22})L$ bits. Its shrink factor is $2^{k+1}$, so
$t=\lfloor L/(k+1)\rfloor+1$ rounds suffice. Now $t(k+1)\le2L$ and $J_0+1\le22(k+1)$, giving $b(n)$.
```

```{figure} ./images/attempt.svg
:name: fig-clique-stable-set-attempt
:alt: Schematic of NE. A miss deletes only T from the starting set. After two hits and negative membership checks, the final intersection is augmented by two missed entries.
:width: 100%

Two possible outcomes for $\mathsf{NE}$, schematically. Columns denote candidates. The first
prediction is tentative. On the right the diamonds restore true entries missed by the predictions.
```

### Any fixed forbidden induced graph

```{prf:theorem} Uniform bound for a forbidden graph
:label: thm-clique-stable-set-forbidden

If $G$ omits an induced copy of $H$ on $h\ge2$ vertices and $J_0\ge20h^3$, there is a deterministic
protocol using at most $\lfloor144h^3L^2/(J_0+1)\rfloor$ bits.
```

```{prf:proof} of [](#thm-clique-stable-set-forbidden)
:nonumber:

Order the vertices of $H$ and read its upper triangle by columns. Require distinct vertices in
both true tests; the membership checks handle equality. Now the all-true count is zero even when
$H$ has twins. With $r\ge h$, $D=r^{4h^2}$ and $e=\binom h2$, the predicted count is at most
$e\,r^e m^h/D<(m/(2r))^h$ since $(2r)^h e\,r^e\le r^{2h+2+e}<D$. Use $m/(2hr)$ instead of $m/(8r)$
in the success rule. At most $h-1$ later positions can exclude choices, giving the same contradiction.

Allow $h$ tests, at most $2hr^2$ attempts, and end a round at $(h+1)M/r$ candidates. Set
$k=\lfloor J_0/(12h^2)\rfloor$ and $r=2^{h+1+k}$. The threshold on $J_0$ gives
$(h+1+k)(4h^2+3)\le (3h/2+J_0/(12h^2))\,5h^2\le J_0$, so $r^{4h^2+3}\le L$. One round costs at most
$h(L+1)+2h^2r^2(D+1)\le6hL$. Its shrink factor is at least $2^{k+1}$.
The same round count as above and $J_0+1\le12h^2(k+1)$ give the bound.
```

```{prf:corollary} Induced subgraphs of hard instances
:label: cor-clique-stable-set-universal

Let $q\ge1$ be an integer. If the game requires more than $\lfloor\log_2 n\rfloor^2/q$ bits,
then $G$ contains every graph on $h$ vertices as an induced subgraph whenever $h\ge2$ and
$576h^3q\le J_0$.
```

```{prf:proof} of [](#cor-clique-stable-set-universal)
:nonumber:

Otherwise [](#thm-clique-stable-set-forbidden) applies, and $L\le2\lfloor\log_2 n\rfloor$ in this
range gives a protocol within the budget.
```

## Exact linear extensions

Use the stable-set polytope [](#def-exponential-lower-bounds-polytopes-stab) and extension complexity
[](#def-extended-formulations-core-xc) of the archive. Equations are free. Write
$x(K)=\sum_{v\in K}x_v$ and $\chi^S$ for the incidence vector of a stable set $S$.

```{prf:lemma} Sufficiency of the clique inequalities
:label: lem-clique-stable-set-hull

If $G$ is perfect, $x\ge0$, and $x(K)\le1$ for every clique $K$, then $x\in\operatorname{STAB}(G)$.
```

```{prf:proof} of [](#lem-clique-stable-set-hull)
:nonumber:

First take nonnegative integer vertex demands $w$ with $w(K)\le k$ for every clique. There are
$k$ stable sets, allowing repetitions and empty sets, meeting the demands exactly. Induct on the
total demand. For binary demands color the induced graph on the positive vertices. Otherwise reduce
one demand $w_v\ge2$ by one. Use induction and choose a resulting set $S$ containing $v$. Subtract
its incidence vector from the **original** demands. Cliques containing $v$ lose one, and on every
other clique the remaining $k-1$ sets cover the new demands exactly. Thus the new clique bound is
$k-1$. Apply induction again and add $S$. Finally take $w_v=\lfloor kx_v\rfloor$ for $k\ge1$.
The averages $w/k$ converge to $x$ and lie in the convex hull of finitely many incidence vectors,
which is closed.
```

```{prf:theorem} From bits to inequalities
:label: thm-clique-stable-set-projection

For a perfect graph $G$, any deterministic $b$-bit protocol for the game gives
$\operatorname{xc}(\operatorname{STAB}(G))\le n+2^b$.
```

```{prf:proof} of [](#thm-clique-stable-set-projection)
:nonumber:

The transcripts reporting disjointness partition the disjoint pairs into at most $2^b$ rectangles
$\mathcal K_i\times\mathcal S_i$: each message constrains only the sender's input once the prefix
is fixed. Since $|K\cap S|\le1$, the sum of their indicators is exactly $1-|K\cap S|$.
Take $x,z\ge0$ and impose $x(K)+\sum_{i:K\in\mathcal K_i}z_i=1$ for every clique $K$.
Every stable-set vector lifts using $z_i=\mathbf1[S\in\mathcal S_i]$, hence so does its convex hull.
Conversely, every projection satisfies the clique inequalities. Apply [](#lem-clique-stable-set-hull).
```

```{prf:corollary} Explicit bound from the prediction protocol
:label: cor-clique-stable-set-xc

Every perfect graph satisfies $\operatorname{xc}(\operatorname{STAB}(G))\le n+2^{b(n)}$.
```

```{prf:corollary} Uniform saving in the exponent
:label: cor-clique-stable-set-saving

For each natural number $q$ and all sufficiently large $n$, every perfect graph on $n$ vertices
satisfies $\operatorname{xc}(\operatorname{STAB}(G))^q\le n^{\lfloor\log_2 n\rfloor}$.
```

```{prf:proof} of [](#cor-clique-stable-set-xc) and [](#cor-clique-stable-set-saving)
:nonumber:

Combine [](#cor-clique-stable-set-perfect) with [](#thm-clique-stable-set-projection).
For the second bound, $q(b(n)+L+1)\le\lfloor\log_2 n\rfloor^2$ eventually, since $J$ tends to
infinity, and $n+2^{b(n)}\le2^{b(n)+L+1}$.
```

## Formalization

`Can` describes a deterministic tree with single-sender messages and an upper bound on the total
number of bits. Its weakening rule restricts the allowed inputs or increases the budget. In
`Multi.CanDiscount`, stages are stated in terms of what the players can do next: if every output
can be finished in $b$ more bits, a stage costing $T$ bits gives a protocol costing $T+b$.
`Multi.increase` is the recursive step and `Multi.communication_bound` chooses one coefficient
before the graph. The conclusion concerns the size of the formulation, not an explicit numerical
value for that coefficient or a running time to generate the formulation. The lift uses the
coordinates of $x$ and $z$ as its only inequalities and imposes the clique equations in an affine
subspace. The projection forgets $z$.

```{literalinclude} ../../lean/Lemmata/PerfectComm/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/clique-stable-set.md
```
