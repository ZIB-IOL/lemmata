---
title: Polyhedral Error Correction and the Complexity of Equilibrium Computation
---

```{include} ../_generated/provenance/polyhedral-error-correction.md
```

## Main result

Our main theorem concerns the complexity of finding an approximate solution to a linear variational inequality.

For a nonempty rational polytope $P\subseteq[0,1]^n$ given by linear constraints and a point $x\in P$, define the **normalized gap**

$$
g_P(x;M)=\frac{1}{n}\max_{z\in P}(z-x)^\top Mx.
$$ (eq-polyhedral-error-correction-gap)

A **matching matrix** $M$ copies coordinates along disjoint directed pairs and is zero elsewhere. For fixed $x$, computing $g_P(x;M)$ is a linear program.

```{prf:theorem} Constant normalized gap
:label: thm-polyhedral-error-correction-core

For some absolute rational $\rho>0$, finding a rational $x\in P$ with $g_P(x;M)\le\rho$ for a matching matrix $M$ is PPAD-complete on each of the following domains.

1. **Fractional perfect matchings.** Coordinates are hyperedges, and $\sum_{e\ni v}x_e=1$ at every vertex. The hypergraph is linear (two edges meet at most once), three-partite and three-uniform. In each part one vertex has degree two and all others have degree three. An integral perfect matching is supplied.
2. **Full-dimensional polytopes.** In addition to the box, impose $|\sum_{i\in S}x_i-1|\le\zeta$ for sets of size at most three. Each coordinate occurs in at most three sets. The common rational width parameter $\zeta>0$ is inverse polynomial. A supplied point has slack at least $\zeta/4$ in every inequality, including the box.
```

On the full cube, setting every target coordinate to one gives zero gap. Our theorem shows that simple linear constraints suffice to make the search PPAD-complete. The hardness persists even when the allowed total gain grows linearly with the dimension, counting every auxiliary coordinate.

## Applications

Our main theorem has applications to open problems in game theory, optimization and machine learning. The common idea is to translate bounds on regret, local improvement or stability into a bound on the normalized gap.

**[Coupled min–max](#thm-polyhedral-error-correction-minmax).** If the payoff is $G$-Lipschitz, every feasible point suffices at radius $\varepsilon/G$. We prove hardness at a constant multiple of this radius, answering the question of @bernasconi2024improved (version 3, page 3) up to the constant.

**[Performative prediction](#cor-polyhedral-error-correction-erm).** @anagnostides2026computational (page 5, after Theorem 3.5) ask whether one can match the tradeoff between accuracy and expansion of @diakonikolas2025pushing (version 3, Theorem 1, part 3, pages 13–14). We achieve that residual scale with exact Euclidean retraining and projection. With expected gradients we give matching bounds up to constants for three stability measures.

The coupled min–max reduction works for either domain in [](#thm-polyhedral-error-correction-core). Fractional perfect matchings suffice for the performative prediction lower bound.

## Polyhedral error correction

An error in one coordinate can contribute as little as $1/n$ to the normalized gap. To detect such an error, we encode a label across many sites. The constraints will force uncertainty at even one site to appear in the average over the entire encoding.

Let $I$ be a finite set with a full-support probability measure $\mu$, and let $\Sigma$ be a finite abelian group. A family $p$ specifies a probability law $p_i$ on $\Sigma$ at each site. Identify a word with the corresponding point masses. Write bars for $\mu$-averages and put

$$
\begin{aligned}
d_i(p)&=1-p_i(0),\\
u_i(p)&=1-\sum_{a\in\Sigma}p_i(a)^2.
\end{aligned}
$$

These are the probabilities of drawing a nonzero symbol and of disagreement between two independent draws. For a convex family $Q$ containing the zero word and at least one other family, define its **max-fractional distance**

$$
\Delta_\mu(Q)=\inf_{p\in Q,\ \max_i d_i(p)>0}
\frac{\bar d(p)}{\max_i d_i(p)}.
$$

```{prf:theorem} Sharp uncertainty bound
:label: thm-polyhedral-error-correction-sharp

Suppose $Q$ is closed under sitewise differences of independent draws from any two members. For $\bar u(p)>0$ write $R(p)=\max_i u_i(p)/\bar u(p)$. For every $\eta>0$,

$$
\sup_{\substack{p\in Q\\0<\bar u(p)<\eta}}
R(p)
=\sup_{\substack{p\in Q\\\bar u(p)>0}}
R(p)
=\frac{1}{\Delta_\mu(Q)}.
$$
```

```{prf:proof} of [](#thm-polyhedral-error-correction-sharp)
:nonumber:

Subtract an independent copy of $p$ from itself. The probability of a nonzero difference at $i$ is exactly $u_i(p)$, so the distance bound applies. Conversely, mix any $p$ of positive mean weight into the zero word with probability $t$. At every site the uncertainty of the mixture is

$$
2t d_i(p)-t^2\left(d_i(p)^2+\sum_{a\ne0}p_i(a)^2\right).
$$

Divide by $2t$ and let $t$ decrease to zero. There are finitely many sites, so both the maximum and the mean converge after rescaling. Their ratio approaches $\max_i d_i(p)/\bar d(p)$ at arbitrarily small positive mean uncertainty. Take the supremum over $p$.
```

For uniform weights on $n$ bits, $n\Delta_\mu$ is the max-fractional distance of the LP decoding polytope [@feldman2005using].

### Local laws and rounding

For each constraint $C_S\subseteq\Sigma^S$, use a law on allowed words with marginals $p_i$ for $i\in S$. Overlapping constraints share marginals. For linear codes, subtracting independent local words preserves these constraints.

```{prf:lemma} Rounding one constraint
:label: lem-polyhedral-error-correction-round

Suppose $\max_i u_i\le\eta$. If distinct local words differ on a fraction at least $\beta>2\eta$ of the sites under a chosen probability measure on $S$, the site modes agree on $S$ with an allowed word.
```

```{prf:proof} of [](#lem-polyhedral-error-correction-round)
:nonumber:

Two independent local words disagree on an expected fraction at most $\eta$. Thus the probability that they differ is at most $\eta/\beta<1/2$. Their collision probability exceeds one half and is at most the largest atom. A word of mass above one half fixes every mode on the set.
```

The modal symbol has probability at least $1-u_i$. Thus any consistent predicate of arity $a$ accepts the modes when $u_i\le\eta$ and $a\eta<1$, by a union bound within that predicate.

### Tensorization

```{prf:theorem} Exact tensorization
:label: thm-polyhedral-error-correction-tensor

Take finitely many families $Q_j$ as in [](#thm-polyhedral-error-correction-sharp) over a common finite field. Assume also closure under multiplying all symbols by any one scalar. On the product of the site sets, require every axis fibre in direction $j$ to belong to $Q_j$. With product weights the resulting family satisfies

$$
\Delta_{\otimes_j\mu_j}(Q_\otimes)
=\prod_j\Delta_{\mu_j}(Q_j).
$$
```

```{prf:proof} of [](#thm-polyhedral-error-correction-tensor)
:nonumber:

Begin at a maximum of $d_i$. Average successively along each axis. Every step retains at least the fraction $\Delta_{\mu_j}(Q_j)$ of the previous value, by applying the fibre inequality at each site being averaged.

For the other direction choose a nonzero family in each factor. At a product site multiply independent field draws from these families. Each fibre is a mixture of scalar multiples of the corresponding family and is therefore legal. The product is nonzero exactly when every factor is nonzero. Its mean weight and maximum weight both factor, so taking infima proves equality.
```

```{prf:lemma} Code hulls
:label: lem-polyhedral-error-correction-hull

For a nonzero linear code, the convex hull of its words in site-law coordinates is closed under differences and scalars. Its $\Delta_\mu$ equals its minimum weighted relative distance.
```

```{prf:proof} of [](#lem-polyhedral-error-correction-hull)
:nonumber:

Scalar multiplication and independent subtraction preserve laws on the code. In a mixture with total mass $b$ on nonzero words, every $d_i\le b$, while $\bar d$ is at least $b$ times the minimum nonzero weight. A lightest nonzero word attains equality. By linearity this weight is the minimum distance.
```

```{prf:corollary} Reed–Solomon line laws
:label: cor-polyhedral-error-correction-rs

On $\mathbb F_q^r$ use uniform weights and a law on evaluations of degree $<k$ on every axis line, where $1\le k\le q$. Then

$$
\Delta=\left(1-\frac{k-1}{q}\right)^r .
$$
```

A nonzero polynomial of degree below $k$ has at most $k-1$ roots, with equality attainable.

```{figure} tensor.svg
:label: fig-polyhedral-error-correction-product
:alt: Starting with one nonzero entry, four entries are nonzero on its row and sixteen on the full five by five grid.

Averaging the nonzero indicator of $c(i,j)=ij$ on $\mathbb F_5^2$. Mixing this word with the zero word in proportions $t$ and $1-t$ gives uncertainty $2t(1-t)$ on the sixteen blue sites and zero elsewhere. The amplification is exactly $25/16$ for every $0<t<1$.
```

```{prf:corollary} The constant used for lookup
:label: cor-polyhedral-error-correction-seven

For $r=k=\kappa\ge1$ and $q\ge8\kappa^2$, Bernoulli’s inequality gives

$$
\left(1-\frac{\kappa-1}{q}\right)^\kappa
\ge 1-\frac{\kappa(\kappa-1)}q
\ge \frac78 .
$$
```

Thus $\max_i u_i\le(8/7)\bar u$. Line marginal errors of at most $\xi$ in $\ell_1$ add $O(\kappa\xi)$ by iteration, since uncertainty is $2$-Lipschitz and the total amplification is at most $8/7$.

```{prf:proposition} Bounded parity checks
:label: prop-polyhedral-error-correction-parity

For binary even-parity checks of sizes between three and a fixed $b$, each variable in at most $D$ checks for fixed $D$, the uniform local-law polytope on $n$ bits has $\Delta\le4n^{-c}$ for some $c=c(b,D)>0$.
```

```{prf:proof} of [](#prop-polyhedral-error-correction-parity)
:nonumber:

Join variables in a common check. At distance $h$ from a root give symbol one probability $2^{-h}/b$, zero for unreachable sites. In a check each probability is at most the sum of the others and their sum $s$ is at most one. For $s>0$ scale by $2/s$ to get a vector in the unit cube of sum two. Its polytope has integral vertices since two fractional entries could exchange mass. Mix the corresponding pairs with total probability $s/2$ and use the zero word otherwise.

Put $B=2+Db$ and $\ell=\lfloor\frac12\log_B n\rfloor$. The ball of radius $\ell$ has at most $B^\ell$ sites by the degree bound and geometric summation. Elsewhere the ratio to the root weight is at most $2^{-\ell}$. The mean-to-maximum ratio is at most $n^{-1/2}+2n^{-(\log_B 2)/2}$.
```

Thus bounded parity checks of this kind cannot give a dimension-independent bound on maximum uncertainty. Reed–Solomon line constraints can, because both the field size and the length of a line grow with the label.

## The direct End-of-Line reduction

PPAD is the class of total search problems reducible to finding another endpoint in an implicitly described directed graph of in- and outdegree at most one, given a source [@papadimitriou1994complexity]. Write $S,B$ for successor and predecessor circuits on bit strings, with $B(0)=0\ne S(0)$ and $B(S(0))=0$. Seek $v\ne0$ with $B(S(v))\ne v$ or $S(B(v))\ne v$.

**Local edges.** A unary stage and two partial circuit transcripts let us check successor and predecessor one cell at a time. Each local predicate reads at most three bits. A failed comparison exposes an endpoint with its input still readable. The transcript construction follows @rubinstein2018inapproximability and the two evaluation orders in @openai2026pcp (Section 2).

**Labels.** For $b$ bits take the least $\kappa\ge2$ with $\kappa^\kappa\ge b$ and a power of two $8\kappa^2\le q<16\kappa^2$. Interpolate the padded bits along each axis. Both sites and words per line number $q^\kappa$, polynomial in $b$. For each stage and pattern of the constantly many bits read by a step, keep a separate branch of local laws. Within a branch the edit is fixed. Adding its encoding translates symbols and therefore acts linearly on their probability vectors.

```{prf:lemma} Reading uncertainty
:label: lem-polyhedral-error-correction-walsh

Replace each symbol by a Walsh sign row and concatenate the expected rows to form $\bar c$. For uniform sites and the root mean square norm on the resulting $m$ signs,

$$
1-\|\bar c\|_{\rm rms}^2=\bar u .
$$
```

```{prf:proof} of [](#lem-polyhedral-error-correction-walsh)
:nonumber:

The rows are orthonormal in the inner product divided by row length. Each expected row therefore has squared normalized norm $\sum_a p_i(a)^2$. Average the identity over sites.
```

Write $c_v$ for the sign vector of a valid label $v$. Distinct labels have normalized inner product at most $1/8$ by the line distance and Walsh orthogonality. When $x$ is near $c_v$, a small comparison $\langle x,c_v-\bar c\rangle/m$ forces $\|\bar c\|_{\rm rms}$ close to one. The uncertainty bound fixes the modes. Unary stage probabilities and the addressed bits select a dominant branch where every local test accepts. Replacing a lookup by the deterministic lift of $v$ gives the comparison.

**Following a path.** For $v\to w$ draw two segments at height zero,

$$
(c_v,c_v)\to(c_v,c_w)\to(c_w,c_w).
$$

A vertical segment enters the known source. The separation of the labels keeps nonincident segments apart. The construction uses the path geometry of @openai2026pcp (Section 10). Two lookups identify nearby segments. Inside a tube the field turns from the forward tangent through an inward direction to the reverse tangent, then upward. Outside endpoint neighbourhoods a feasible move gains a constant.

**Paying for every coordinate.** Approximate the fixed number of continuous layers by rational affine operations and clipping. Give a free variable $U$ direction $L-U$ for affine input $L$. Moving to $\operatorname{clip}_{[-1,1]}L$ gains at least the squared clipping error. Small gain on each block therefore controls the accumulated root mean square error. A remaining state move would contradict the constant gain unless a lookup reveals an endpoint.

```{prf:proof} of [](#thm-polyhedral-error-correction-core)
:nonumber:

Here is the final conversion of the comparisons above. Write a signed variable as $2p-1$ and introduce its complement. Binary sum trees implement $a+b=c$ by $a+b+(1-c)=1$. For each affine coefficient use fresh disjoint source and target copies, complementing the target for a negative sign. Weight a scalar like $m$ array entries. The weighted absolute coefficient sum is $O(m)$. Choose a polynomial replication factor $K$ clearing denominators and at least the previous incidence count. The gain becomes $Km$ times the logical gain while the total dimension stays $O(Km)$.

Take three coloured copies of each row. Tie occurrences using a gadget with internal edges $((0,i),(1,j),(2,i+j))$ modulo three except $(i,j)=(0,0)$ and one external incidence at each $(c,0)$. Summing each colour forces the three external values equal. The matchings $j=i+1$ and $j=i\ne0$ realize common values zero and one, so interpolation realizes every value. Chaining these gadgets preserves comparisons. Pad short rows by forced zeros except one two-variable row per colour. The known source has an integral lift.

For the full-dimensional version omit padding and relax every row. Errors along a chain grow at most linearly, and eliminating sum trees costs only a polynomial factor. Choose $\zeta$ inverse polynomial so these losses fit the lookup and comparison budgets. Separate components let a comparison replace just its own variables by exact values. Mixing the integral point with weight $\zeta/2$ on the all-half vector supplies the promised slack. This gives both hardness reductions. Membership follows below.
```

### Membership and a second route

```{prf:proposition} Membership
:label: prop-polyhedral-error-correction-membership

For any rational matrix $M$ and positive binary rational tolerance the normalized search problem on a nonempty explicit rational polytope in the cube belongs to PPAD.
```

```{prf:proof} of [](#prop-polyhedral-error-correction-membership)
:nonumber:

Let $T(x)=\Pi_P(x+Mx)$ and take a rational $B\ge\max(1,\|M\|_2)$ of polynomial bit length. Projection is exactly computable on rational inputs by convex quadratic programming. The map has sup-norm Lipschitz bound $n(1+B)$. Triangulate a sufficiently fine cube grid. Colour a vertex by the first coordinate that is zero or strictly increases under $T$, and by zero if none exists. The oriented Sperner path gives an End-of-Line instance. A fully coloured simplex of mesh $h$ gives sup residual at most $(1+n(1+B))h$ at its zero-coloured vertex. The grid needs only logarithmically many bits in $1/h$ per coordinate.

For $p=T(x)$ the projection inequality gives $g_P(p;M)\le(1+B)\|p-x\|_{\rm rms}$. Thus it suffices to request residual $\rho/(1+B)$. This is a weak fixed-point argument [@etessami2010complexity]. The formal membership construction also handles exact feasibility repair.
```

```{prf:proposition} Reduction from weak Nash
:label: prop-polyhedral-error-correction-weak

Fix rational $\varepsilon,\delta\in(0,1)$. In a two-action polymatrix game on $m\ge1$ players of degree at most three with rational edge payoffs in $[0,1/3]$, seek a product profile with regret above $\varepsilon$ for at most $\delta m$ players. This problem reduces to either domain of [](#thm-polyhedral-error-correction-core) at a fixed positive gap with $O(m)$ coordinates. In the full-dimensional case two variables per row and two nonbox occurrences per variable suffice, even with a sufficiently small constant row tolerance.
```

Mean regret is already the cube gap for the affine vector of action-payoff differences. Round coefficients to a fixed grid, encode signed copies by short complement chains, and charge rounding and row errors against $\varepsilon\delta$. Markov’s inequality then bounds the fraction of high-regret players. Weak Nash hardness is an external premise for this route [@babichenko2016almost; @openai2026pcp], specifically Corollary 11.2, pages 130–131 of the latter preprint. The direct construction starts from the two circuits themselves.

## Coupled min–max

A coupling constraint can prevent either player from moving far enough to reveal a large gap. Here two feasible moves suffice. Adding the players’ gains cancels the terms that depend on the starting separation.

On a nonempty jointly constrained polytope $K\subseteq[0,1]^{2d}$, one player minimizes $f$ and the other maximizes it. Neither may gain more than $\varepsilon$ by a feasible unilateral move of length at most $\delta<\sqrt{2\varepsilon/L}$. Distances are Euclidean and feasibility is exact. Circuits supply $f$ and its gradient with Lipschitz bounds $G,L$. This is Problem 4 of @bernasconi2024improved (page 12). Their Theorem 3.1 (page 14) gives hardness at a ratio $G\delta/\varepsilon$ of order $\sqrt d$.

```{prf:theorem} Hardness at the Lipschitz scale
:label: thm-polyhedral-error-correction-minmax

For an absolute $C_*>1$, the search problem is PPAD-hard at $G\delta=C_*\varepsilon$. One can fix $|f|\le1$, $G=1$, $L=2$, $\delta=a$ and $\varepsilon=2a^2$, where $a=\rho/128$ for a fixed hard gap. Thus $C_*=1/(2a)$. The shared constraint can be a maximum of affine violations scaled into $[-1,1]$.
```

Impose $x,y\in P$ and $\|x-y\|_\infty\le a$. Take $f(x,y)=\gamma(y-x)^\top Mx$. The minimizer can move to $y$ and the maximizer to $(1-a)x+az$ for any $z\in P$. Their gains sum to $\gamma a(z-x)^\top Mx$. This cancellation works even on the boundary of the band.

```{prf:proof} of [](#thm-polyhedral-error-correction-minmax)
:nonumber:

Put $q=\lceil\sqrt d\rceil$. Take a fraction $\lambda=\delta/(2aq)\le1$ of each move. Both are local. Writing $h=y-x$, their summed gain is

$$
\gamma\lambda\big[a(z-x)^\top Mx-(1-\lambda)h^\top Mh\big].
$$

There are at most $d/2$ pairs, so $|h^\top Mh|\le da^2/2$. For $\varepsilon=4a\gamma q\delta$ this gives
$g_P(x;M)\le16aq^2/d+a/2<\rho$.

For the bounded version use $\gamma=1/(2q^2)$ and radius $aq$ before scaling both blocks down by $q$. On the scaled feasible set the payoff is $\tfrac12(y-x)^\top Mx$. Extend it to the whole cube by replacing each coordinate $u$ by $H(qu)/q$, where
$H(t)=t-(t-1)_+^2/2+(t-2)_+^2/2$.
This leaves values and first derivatives unchanged on the feasible set. The saturating function is bounded by $3/2$ with derivative in $[0,1]$. Disjointness gives gradient norm below one and absolute Hessian row sums at most $7/4$ on smooth pieces. The gradient is continuous, giving the stated global bounds.
```

The distinction between joint and product constraints matters here. For product constraints, @bernasconi2026complexity (version 1, Theorem 6.2, page 13) prove hardness of finding approximate fixed points of gradient descent–ascent with polynomially bounded parameters. Their Section 8 (page 19) asks about constant parameters. Our construction uses a joint constraint.

## Performative prediction

The distribution of the data can depend on the model in use. Retraining freezes that distribution and minimizes the resulting risk. A stable model remains optimal on the data it induces.

For deployment $x$, write $\mathcal R_x(u)=\mathbb E_{\xi\sim\mathcal D(x)}\ell(u;\xi)$, assume the expected gradient equals $A_x(u)=\nabla\mathcal R_x(u)$ and let $T(x)=\arg\min_u\mathcal R_x(u)$. Define

$$
\begin{aligned}
g(x)&=\max_u\langle A_x(x),x-u\rangle,\\
r(x)&=\|x-T(x)\|,\\
e(x)&=\mathcal R_x(x)-\mathcal R_x(T(x)).
\end{aligned}
$$

Here $g$ measures first-order improvement, $r$ measures how far retraining moves the model, and $e$ measures the decrease in frozen risk. The first is the error in Definition 2.4 of @anagnostides2026computational (page 4).

We use their Assumptions 2.3 and B.1 (pages 4 and 13). In a fixed norm assume $\alpha$-strong convexity in $u$ and a gradient $\beta$-Lipschitz into the dual norm separately in $u$ and the datum. Assume $L$-Lipschitz distribution shift in Wasserstein-1 for the data norm. Write $\lambda=L\beta/\alpha$ and $s=(\lambda-1)_+$. Use a nonempty bounded rational polytope of diameter at most $D$, a supplied feasible centre $c$, and $\|x-c\|\le R$. One can take $R=D$. Supply rational bounds, including norm equivalence with Euclidean coordinates, and a polynomial-time expected-gradient evaluator at feasible rational arguments to absolute error $2^{-b}$ in time polynomial in $b$ and input length.

```{prf:theorem} Damping the deployment
:label: thm-polyhedral-error-correction-upper

For every $\eta>0$ one can compute a single feasible point in time polynomial in the input length and $\log(2+1/\eta)$ with

$$
\begin{aligned}
g(x)&\le\eta+\alpha sRD,\\
r(x)&\le sR+\sqrt{\eta/\alpha},\\
e(x)&\le\eta+\tfrac12\alpha s^2R^2.
\end{aligned}
$$
```

```{prf:corollary} Euclidean improvement
:label: cor-polyhedral-error-correction-euclidean

In Euclidean norm the first bound improves to $\eta+\alpha sR^2/4$ at a point satisfying the other two bounds as well.
```

```{prf:proof} of [](#thm-polyhedral-error-correction-upper) and [](#cor-polyhedral-error-correction-euclidean)
:nonumber:

Set $h(x)=(x+sc)/(1+s)$. The deployment change in $A$ costs at most $\beta L$ times the deployment distance by coupling the data. Thus $F(x)=A_{h(x)}(x)$ is monotone since $\alpha-\beta L/(1+s)\ge0$. Its distance to $A_x(x)$ is at most $\alpha sR$ in dual norm.

Solve the monotone inequality to gap $\eta$. One implementation adds a small strongly monotone linear term and takes a projected step small enough to be nonexpansive. A central ellipsoid cut perpendicular to the residual preserves a ball around a fixed point until the residual is small. Extending by projection accommodates lower-dimensional domains. The radius and the required evaluation precision cost logarithmically in the inverse tolerance.

Comparing with $T(x)$ gives $\alpha r^2\le\eta+\alpha sRr$ and $e\le\eta+\alpha sRr-\alpha r^2/2$. Complete the square. In Euclidean space use $F(x)=A_x(x)+\alpha s(x-c)$ instead, and bound $\langle x-c,u-x\rangle$ by $\|u-c\|^2/4$.
```

```{prf:corollary} Exact retraining queries
:label: cor-polyhedral-error-correction-erm

With Euclidean projection and exact retraining, $R\le D$, $D>0$ and $\lambda\le1+\varepsilon/D$, a point with $r(w)\le\varepsilon$ takes $O(1+d^2\log(2+D/\varepsilon))$ retraining calls in dimension $d$.
```

Indeed $(T+sc)/(1+s)$ is nonexpansive. Residual $\nu$ for this map gives $r(w)\le\nu+sR/(1+s)$. Take $\nu=\varepsilon^2/(D+\varepsilon)$. This counts exact-real queries. The encoded version additionally assumes exact rational retraining outputs and polynomial evaluation cost.

To recover the first-order guarantee, return $x=T(w)$. Optimality under the distribution at $w$ gives $\langle A_w(x),x-u\rangle\le0$. Changing the deployment to $x$ costs at most $\beta Lr(w)$ in dual norm, so $g(x)\le\alpha\lambda D r(w)$. For bounded $D$ and $\alpha$ this gives first-order error of order $\varepsilon$. Theorem 3.5 of @anagnostides2026computational (pages 5 and 17) gives a fourth-root bound. Our retraining argument uses the stronger oracle specified above.

```{prf:theorem} Three hardness scales
:label: thm-polyhedral-error-correction-lower

Fix $0<c_0<\min\{\rho/128,\rho^2/(2\cdot128^2)\}$. For positive rational $D,\alpha$ and rational $0<s\le1$, each of the following targets separately is PPAD-hard on Euclidean domains of diameter between $D/2$ and $D$ with sensitivity ratio at most $1+s$.

$$
\begin{aligned}
g(x)&\le c_0\alpha sD^2,\\
r(x)&\le c_0sD,\\
e(x)&\le c_0\alpha s^2D^2.
\end{aligned}
$$
```

With $R=D$, the upper and lower bounds therefore agree up to constants at scales $\alpha sD^2$, $sD$ and $\alpha s^2D^2$, respectively.

Here $s$ specifies an upper bound on the excess. For $\theta=D/(4\lceil\sqrt n\rceil)$ use $\theta P\times[0,D/2]^2$, extend $M$ by one more pair to $M'$, and deploy the point mass at $(I+sM')x$ with loss $\alpha\|u-\xi\|_2^2/2$. The actual ratio is $\sqrt{1+s^2/4}+s/2$. The parameters can be supplied in binary or generated in polynomial time.

```{prf:proof} of [](#thm-polyhedral-error-correction-lower)
:nonumber:

The last pair realizes the norm of the shear. The frozen gradient is $-\alpha sM'x$. Varying just the first block, written $\theta y$, gives $g(x)\ge\alpha sD^2g_P(y;M)/64$. Projection gives $g(x)\le 2\alpha D r(x)$, and strong convexity gives $e(x)\ge\alpha r(x)^2/2$. Each target therefore yields the original gap threshold.
```

## Lean scope

The reductions decode every valid answer under the stated promises. Testing arbitrary inputs for feasibility or checking arbitrary gap claims lies outside these reductions. Dimensions and indices are generally unary, rational data binary. The direct proof starts from End-of-Line. The separate reduction from weak Nash takes its source hardness as an external premise. The circuit definitions and bit-stack machine library adapt [OpenAI’s Lean sources](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability) under the [Apache 2.0 license](LICENSE.txt). The adapted files describe the changes to namespaces, imports and module declarations.

The following consequence of [](#thm-polyhedral-error-correction-sharp) illustrates how the cutoff enters the formalization.

```{literalinclude} ../../lean/Lemmata/PolyhedralPPAD/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/polyhedral-error-correction.md
```
