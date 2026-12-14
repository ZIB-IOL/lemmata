---
title: How one row size can cost a logarithm
---

The two [lower bounds](index.md#sharp-layers) use the same trees. What changes is the order in
which we choose a row. To bound **fractional** covers we average over many probabilities of
including a vertex. To bound **integral** covers we fix the size, inspect the rectangles that
can use a given tree, and choose a row that avoids them. The logarithm now comes from varying
the number of vertices we are prepared to delete, not from varying the size of the row.

This page gives the argument behind [](#thm-spanning-tree-xc-lower-bound-sharp-fractional) and
[](#thm-spanning-tree-xc-lower-bound-single-layer). File names refer to the `Sharp/` directory.
Use $L=\ln n$, $z=L^{-5}$ and $\lambda=3/4$. We work for sufficiently large $n$; the numerical
estimates in `Scales.lean` allow $L\ge10^{20}$ and $n\ge L^{100}$. We can assume the proposed
cover costs at most $n^2 L$, since otherwise the lower bounds already hold.

## A common family of trees

**Reduce to a polynomial number of rectangles.** For the integral problem let $r$ be the
number of rectangles and $m=1$. For the fractional problem the shallow matrix has a positive
entry for $n\ge3$ (take the two endpoints of a length-two path in a star), so the cost $C$
of any cover is at least one. Draw
$r=\lceil(1+2/L)mC\rceil$ independent rectangles with probabilities proportional to their
weights, where $m=n^5$. Each positive entry is hit with probability at least $1/C$ per draw.
For a hit count $Z$, the exponential moment at $-1/L$ gives
$$
\Pr(Z<m)\le \exp\left(\frac mL-\frac r{(L+1)C}\right)
\le \exp\left(-\frac{m}{L(L+1)}\right).
$$
There are at most $2^{n^3}$ positions, so one sample covers every positive entry at least
$m$ times. Thus $r\le n^{12}$ in both cases and $r\le(1+3/L)mC$, taking $C=r$ for the
integral case. The multiplicity matters: rounding to an ordinary cover would lose the leading
constant. See `Sparsify.lean` and `Application.lean`.

**Choose auxiliary stars.** For a row family $\mathcal A$ define its completion density by
$$
 d_q(I)=\Pr\{\exists S\in\mathcal A:\ I\subseteq S\subseteq I\cup Y_q\},
$$
where $Y_q$ includes each vertex independently with probability $q$. Call $a$ *eligible* if
$d_{4z}(\{a\})<1/128$. Repeatedly reserve disjoint stars on a set $D$ of vertices. Once a
row of a rectangle lies in a single star and contains its center, no tree containing that star
can belong to the rectangle: the row has slack zero. For the other rectangles use only rows
avoiding $D$ and recompute the densities.

Here is why $|D|\le n/L$ suffices. Among families still having more than $n/8$ ineligible
vertices, some center is ineligible for at least an eighth of the families. A sample at rate
$L^{-3}$ completes each such singleton with probability at least $7/8$: take the union of
independent trials at rate $4z$, using that completion is increasing. By the first moment
bound one can use at most $2n/L^3$ leaves and complete at least half the families at that
center. Use only leaves outside the earlier stars. Each step removes at least a sixteenth of
the remaining problem families, and deleting vertices cannot increase a completion density.
After $\lceil256L\rceil$ steps there are none. From now on an eliminated family is treated
as empty; each surviving family has at most $n/8$ ineligible vertices. See `Trim.lean`.

**Expose a tree before a row.** Sample $Y=Y_\lambda$ and put $X=Y\setminus D$. We will
choose one such $X$, common to the entire cover. For every ordered triple of distinct vertices
$b,a,t\in X$, make a tree with spine $a$–$t$–$b$. Attach $X\setminus\{a,b,t\}$ to $b$,
the other vertices outside $D$ and $X$ to $a$, and each reserved star by its center to $t$.
The tree has radius at most two. Every row
$$
 S=\{a,b\}\cup R,\qquad R\subseteq X\setminus\{a,b,t\},
$$
has slack one. In particular the *same* tree works for every choice of $R$.

For each family let $F_b$ be the vertices in $X\setminus\{b\}$ forced by $b$ in all rows
of the family contained in $X$, and let $E_b$ be the vertices of $X$ excluded from every
such row through $b$. Write $d=|E_b|$. If a rectangle uses this column, then
$a\in F_b$ and $t\in E_b$: any row in $X$ through $b$ that omits $a$ or contains $t$
is connected. Also, no row through $a$ can have all its other vertices outside $X$ and $D$.
These are the two star tests in `Stars.lean` and `Veto.lean`.

## How much one rectangle can contribute

Call a pair *robust* if $d_{2z}(\{u,v\})\ge1/64$, and a triple *robust* if
$d_z(\{u,v,w\})\ge1/32$. For each $b$ form a graph $H_b$ on the vertices, joining $a$ to
$v$ when $\{a,v\}$ and $\{a,b,v\}$ are both robust. The vertex $b$ is isolated. The graphs
use the families after the star deletions but **before** sampling $Y$.

For every singleton, pair or triple $I$ passing the relevant density test, we can complete $I$
using added vertices of either color, even forbidding any one added vertex. More precisely, for
every $v$ there is a row $I\subseteq S\subseteq I\cup(Y\setminus\{v\})$ and likewise with
$Y^c$ in place of $Y$. Forbidding $v$ decreases the starting probability by at most $4z$. Repeating
independent trials up to the smaller color density $1/4$ makes the failure probability at most
$\exp(-30L)$ per test. A union bound over the polynomially many tests, and concentration of
$|Y|$, give these properties and $|X|\ge(\lambda-2/L)n$ except with probability at most
$1/(10L)$.

For a rectangle using the column, the two star tests now imply that both hubs are eligible,
that $N_{H_b}(a)\subseteq X$, and that $X\setminus\{a\}$ is independent in $H_b$. For example,
a neighbor outside $X$ would let us complete the robust pair on the $a$ side, while an edge in
$X\setminus\{a\}$ would let us complete the corresponding triple on the $b$ side avoiding $a$.
Call the spine *live* for that rectangle if these conditions and $a\in F_b$, $t\in E_b$ hold.
A live spine lists the $h=|N_{H_b}(a)|$ neighbors of $a$ as candidates. Charge $h/d$ to it;
nonlive spines contribute zero. For fixed $b,a$ there are at most $d$ possible vertices $t$.
The sum of charges for one rectangle is therefore bounded by $\sum_{b\in X}g(H_b,X)$, where
$$
 g(H,X)=\sum_{a\in X}\deg_H(a)\,
 \mathbf1\{N_H(a)\subseteq X,\ X\setminus\{a\}\text{ independent in }H\}.
$$

```{prf:lemma} The graph estimate
:label: lem-spanning-tree-xc-lower-bound-link-score

For every finite simple graph $H$, $\mathbb E\,g(H,Y_\lambda)\le 2\lambda^2=9/8$.
A single edge attains equality.
```

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-link-score)
:nonumber:

Induct on the vertex count. An edgeless graph scores zero. Choose a maximum-degree vertex
$c$, of degree $j\ge1$. If its component is a star centered at $c$, the expected score of
that component is
$$
j\lambda^{j+1}+j\lambda^2(1-\lambda)^{j-1}\le9/8
$$
by checking $j=1,2,3$ and then using monotonicity. If there are edges elsewhere, each of the
two parts can contribute only if the other part induces no edge, an independent event of
probability at most $1-\lambda^2=7/16$. If there are no other edges, the star bound suffices.

Otherwise some neighbor of $c$ has another neighbor, so $j\ge2$. The term at $c$ requires
that other neighbor to be absent in addition to the closed neighborhood being present
(if these requirements conflict, the term is zero). Its expectation is at most
$243/1024$, since $i\lambda^{i+1}\le243/256$. Each neighbor's term requires all other
neighbors of $c$ to be absent, so their total is at most
$(243/256)j(1-\lambda)^{j-1}\le243/512$. For terms outside the closed neighborhood, the event
$c\notin Y$ contributes at most $(1-\lambda)9/8$ by induction after deleting $c$. When $c$ is present,
these terms require every neighbor of $c$ absent and cost at most
$\lambda(1-\lambda)^j9/8$ by induction off the closed neighborhood. The four bounds sum to
less than $9/8$.
```

Since $b$ is isolated, imposing $b\in Y$ costs a further factor $\lambda$. No edge uses $D$,
so deleting $D$ cannot increase the score. Averaging over the good samples gives a common $X$
with

$$
 \sum_{i=1}^r\ \sum_{b,a,t\text{ live for }i}\frac{h_i}{d_i}
 \le (2\lambda^3+1/L)nr .
$$ (eq-spanning-tree-xc-lower-bound-budget)

See `Graph.lean`, `Ground.lean`, `Prepare.lean` and `Prices.lean`. The constant $2$ here
is what gives the leading $\binom n2$ below.

## Captures without a listed vertex

We give the error estimates used in both counts. Take $p=k/n$ with $L^{40}\le k\le n/L^{20}$
and an integer threshold $L^6/p\le U\le n/L^{28}$. A *capture* means the spine is live and
$\{a,b\}\cup R$ belongs to the family. It is necessary, not sufficient, for a rectangle to
cover the planted entry. Call $(a,b)$ *rich* if at least $n/2$ vertices extend it to a robust
triple. Call a vertex *weak* for this pair if it does not extend it to a robust triple.

**Rare failures.** Discard a capture if $d>U$, if the implications $v\to w$ for $w\in F_v$
have no vertex cover of size at most $8U$, or if the pair is not rich and $R$ contains fewer
than $k/100$ weak vertices. Suppose $W\subseteq X\setminus\{a,b,t\}$ has size at least
$5n/8$ and $|X\setminus W|\le(1-1/L)U+3$. For independent sampling of $R$ inside $W$ at
any rate in $[p,2p]$, the discarded event has probability at most
$$
 3\exp(-pU/(10000L)).
$$
Indeed, in the first case the row must avoid the surviving exclusions, at least $U/L-3$ of
them. In the second, a maximal matching gives at least $U$ disjoint implications in $W$;
each is violated independently with probability at least $p/2$. In the third, at least $n/8$
weak vertices remain, so the binomial lower tail applies. See `Failures.lean`.

**Increasing events.** For each family let $Q_i(Y')$ be the event that *some* $R\subseteq Y'$
inside $X$, avoiding $a,b$ and all listed vertices of that family, gives a nondiscarded capture.
We do not require $|R|=k$ in this event. This projection is increasing, even though membership
in the original row family need not be. At rate $4p$ its probability is bounded by a number
$P_i=P_i(b,a,t)$ such that

$$
 \sum_{b,a,t} P_i\le 10^{12}\left(nU(p/z)^2+U^2p/z^4\right).
$$ (eq-spanning-tree-xc-lower-bound-penalties)

Here and below spine sums are over distinct vertices in $X$. We explain the estimate, since
an error merely linear in $p$ for every pair would lose the logarithm.

```{prf:lemma} Two sampling rates
:label: lem-spanning-tree-xc-lower-bound-two-level

Let $F$ be an increasing event on subsets, with $\Pr_z(F)\le1/32$ and
$\Pr_z(F(Y_z\cup\{v\}))\le1/16$ for every $v$. If $0<q\le z/2$ and $z\le1/2$, then
$\Pr_q(F)\le10^6(q/z)^2$.
```

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-two-level)
:nonumber:

Write $f=\mathbf1_F$, $u=\mathbb E_q f$ and $\rho=q/z$. Couple $Y_q\subseteq Y_z$ by
adding absent vertices independently at rate $(z-q)/(1-q)$. Expand
$\mathbb E[f(Y_z)\mid Y_q]=\mathbb E_z f+B+R$ in centered products of the bits at rate $q$,
with $B=\sum_v c_v(\mathbf1_{v\in Y_q}-q)$ linear and $R$ of degree at least two.
The squared norm on degree $j$ contracts by $(q(1-z)/(z(1-q)))^j$, by independence and
the one-bit covariance. Hence $\mathbb E_q B^2\le\rho$ and $\mathbb E_q R^2\le\rho^2$.
Monotonicity and the forced-coordinate bounds give $0\le c_v\le1/16$.

Put $x=\mathbb E_q(fB)$ and $y=\mathbb E_q(fB^2)$. The conditional expectation is one on
$F(Y_q)$, so Cauchy–Schwarz gives
$$
 u\le u/32+x+\rho\sqrt u,\qquad x^2\le uy.
$$
On expanding $B^2$, its off-diagonal part has squared norm at most $2\rho^2$ by orthogonality.
For the diagonal use $(\xi-q)^2=(1-2q)(\xi-q)+q(1-q)$ and
$\mathbb E_q[f(\xi-q)]\ge0$ for each bit. Thus $y\le x/16+\rho u+2\rho\sqrt u$.
If $\sqrt u>1000\rho$, these inequalities imply $x\ge u/2$ and simultaneously
$x/2\le y\le x/16+u/100$, a contradiction.
```

This finite expansion is in `Tensor.lean`, `Noise.lean`, `Spectral.lean`, `Moments.lean`
and `TwoLevel.lean`. To see how it enters [](#eq-spanning-tree-xc-lower-bound-penalties),
set $P_i=0$ unless the spine is live, $d\le U$ and the small vertex cover exists. Otherwise
apply these cases in order (`Requests.lean`, `Robust.lean`, `Penalties.lean`):

1. If $|F_b|\ge3$, take $P_i=(4p)^{|F_b|-1}$: all forced vertices except $a$ must be
   sampled. Summing over $a\in F_b$ costs $O(p^2)$ per $b$ before counting $t$.
2. For a rich pair take $P_i=pU\ge1$. There are at most $100/z^3$ such ordered pairs with
   eligible endpoints in a family, as explained below.
3. Call $(a,b)$ exceptional if $\{a,b\}$ is robust or some robust triple $\{a,b,v\}$ has
   $\{a,v\}$ nonrobust. For an exceptional pair that is not rich, take $P_i=10^4p/z$.
   At least $k/100$ weak vertices must be sampled and complete the triple to a row. For each
   such vertex the probability is at most $4p\cdot4p/z$: sample it and use the sparse
   completion bound on the other bits. The latter bound follows by repeating independent
   trials up to rate $z$. Summing over the vertices gives the claim since $k=np$.
4. Otherwise, apply [](#lem-spanning-tree-xc-lower-bound-two-level) at $q=4p$ to the event
   that $\{a,b\}$ can be completed after removing the listed vertices from the sample. Its
   probability at $z$ is at most $1/64$. Forcing one extra vertex either has no effect or
   adds at most $1/32$, since every robust triple extension is listed. Take
   $P_i=10^{10}(p/z)^2$.

For the counts in cases 2 and 3, a first sample at rate $z$ can find a robust extension,
then a second independent sample at the same rate can complete it. More than $1/z$ robust
triple extensions would therefore make the base pair robust. Similarly each eligible vertex
has at most $1/(2z)$ robust pair partners. At an eligible vertex, the graph of robust triples
through it has matching number at most $1/z^2$ by the same two-sample argument with disjoint
pairs. Thus it has a vertex cover of size at most $2/z^2$.

For fixed eligible $a$, restrict this last graph to its nonrobust pair partners. Its maximum
degree is at most $1/z$, so its nonisolated vertices, together with the robust pair partners,
give at most $20/z^3$ exceptional choices of $b$. The $8U$-vertex implication cover then
gives at most $200U/z^3$ exceptional ordered choices in case 3: either $b$ is in the cover
and forces at most two choices of $a$, or $a$ is in the cover. For rich pairs, count incidences
with eligible third vertices. Each rich pair is robust and has at least $3n/8$ eligible
extensions. For each eligible third vertex, the possible pairs meet a cover of size $2/z^2$
and have maximum degree $1/(2z)$ on eligible endpoints. Double counting gives the claimed
rich-pair bound. Counting at most $U$ choices for $t$ now gives
[](#eq-spanning-tree-xc-lower-bound-penalties).

## Fractional covers: vary the sampling rate

Fix a spine. For each admissible integer $k$ use $p=k/n$, $U=\lceil L^6/p\rceil$ and
sample $R$ at rate $p$ off the spine in $X$. Here $k$ indexes a **rate**, not an imposed
cardinality. Every $R$ gives at least $m$ captures. Each capture not charged to a failure or
$Q_i$ must hit a listed vertex while avoiding the $d_i-1$ exclusions other than $t$. Thus
`FractionalCharge.lean` gives, summing over the rectangles for which the spine is live,
$$
 (1-1/L)m\le\sum_i h_i p(1-p)^{d_i-1}+\sum_i P_i.
$$
The exponentially small failures fit in $m/L$. After summing over spines, the penalties cost
at most $n^3m/L$ by [](#eq-spanning-tree-xc-lower-bound-penalties), $r\le2mn^2L$,
$pU\le2L^6$ and $UL^{30}\le n$. There remain at least $(\lambda^3-10/L)n^3m$ units in the
first sum over all spines. Divide by $k$ and sum over $k$. Each listed vertex costs at most
$$
 \frac1n\sum_{k=1}^n(1-k/n)^{d_i-1}\le\frac1{d_i},
$$
by telescoping consecutive $d_i$-th powers. The harmonic sum over $L^{40}\le k\le n/L^{20}$
is at least $L-60\ln L-5$.

(fixed-size-deletion)=
## Integral covers: vary the deletion threshold

Now fix $k$, $p=k/n$, and a spine. For every admissible $U$, list the candidates of all live
rectangles with $d_i\le U$, counting repetitions. With $h_i=0$ on nonlive spines, we claim
$$
 (1-1/L)U\le \sum_{i:\,d_i\le U} h_i+\frac{L^3}{p}\sum_i P_i .
$$
If not, delete the listed vertices and the spine from $X$ to get $W$. Fewer than
$(1-1/L)U$ candidates were deleted, so the failure bounds still hold. Also
$\sum_i P_i<pU/L^3$. This excludes case 2 above, and all other penalties are at most $1/2$.
By Harris' inequality [@harris1960lower] the probability at rate $4p$ of avoiding **all** the
increasing events $Q_i$ is at least
$$
 \prod_i(1-\Pr_{4p}(Q_i))\ge \exp(-2\textstyle\sum_i P_i).
$$
Avoidance is decreasing, so it survives intersection with $W$ and uniform thinning to $k$
vertices whenever at least $k$ survive. Thus, for a uniform $k$-subset $R$ of $W$,
$$
 \Pr(\text{no }Q_i(R))\ge \exp(-2\textstyle\sum_i P_i)-\Pr(|Y_{4p}\cap W|<k)
 \ge \exp(-2\textstyle\sum_i P_i)-\exp(-k/100).
$$
The discarded failures need not be monotone. For those, condition instead on size $k$
at rate $k/|W|\in[p,2p]$. The binomial
mass at its mode is at least $1/(|W|+1)$. Now
$$
 \exp(-k/100)+3r(n+1)\exp(-pU/(10000L))<\exp(-2pU/L^3)
$$
by $pU\ge L^6$, $U\le n/L^{28}$ and $r\le n^2L$. Some $k$-set therefore avoids all the
requests and all the failures. It misses every listed vertex by construction, so its row is
uncovered. This proves the claim (`Deletion.lean`, `SliceChoice.lean`).

Summing over spines and using [](#eq-spanning-tree-xc-lower-bound-penalties) leaves at least
$(\lambda^3-10/L)n^3U$ listed vertices with multiplicities. Divide by $U(U+1)$ and sum over
$L^6/p\le U\le n/L^{28}$. Each candidate costs at most
$\sum_{U\ge d_i}1/(U(U+1))=1/d_i$. This time the harmonic sum is at least
$\ln k-34\ln L-5$, **at the one fixed row size** $k+2$.

## The common last step

Write $u=L-60\ln L-5$ in the fractional case and $u=\ln k-34\ln L-5$ in the integral case.
In both cases [](#eq-spanning-tree-xc-lower-bound-budget) yields
$$
 (\lambda^3-10/L)n^3mu\le(2\lambda^3+1/L)nr.
$$
Using $r\le(1+3/L)mC$ and $u\le L$ gives $C\ge\binom n2(u-100)$. This is where the absolute
loss $105$ comes from. The aggregation and rounding are in `SumCost.lean`, `Prices.lean`,
`Integrate.lean` and `Scales.lean`; `Counting.lean` supplies the probability estimates for both
arguments, and `Application.lean` applies them to actual covers of the two slack matrices.
