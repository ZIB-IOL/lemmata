---
title: "The matching polytope does not admit fully-polynomial size relaxation schemes [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/matching-relaxation-schemes.md
```

:::{note}
This entry formalizes results of the paper *The matching polytope does not admit
fully-polynomial size relaxation schemes* by Gábor Braun and Sebastian Pokutta
[@braun2014matching; @braun2015matching]: the exponential lower bound on the nonnegative rank of
the slack matrix $S^{+\varepsilon}$ of the matching problem, for every $0 \le \varepsilon < 1$,
through its common information (Proposition 3.2), and with it Theorem 3.1: the formulation
complexity $2^{\Theta(n)}$ of the approximation problem $\mathrm{Matching}(n)^*_\varepsilon$,
the lower bound $2^{\Omega(n)}$ for the matching problem with approximation factor
$1 - \varepsilon/n$, and the nonexistence of a fully polynomial-size relaxation scheme. Numbers
refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Proposition 3.2.** The proposition writes the number of vertices as
$n = 2(k - 3)m + l + 3$ for some $l \lt k$. The construction before it uses a matching $H$ of
three edges on six vertices, $m$ chunks of $2(k - 3)$ vertices each and a remainder of
$l \lt 2(k - 3)$ vertices, so the relation is $n - 6 = 2(k - 3)m + l$ with $l \lt 2(k - 3)$, as
stated in Section 3.1. With the relation of the proposition and $l \lt 3$, the six vertices of
$H$ and the $m$ chunks do not fit into the $n$ vertices.
:::

Let $M$ be a perfect matching of the complete graph on $n$ vertices and let $U$ be a set of
vertices of odd size. At most $(|U| - 1)/2$ edges of $M$ lie inside $U$, and the difference is
half the number of edges of $M$ that leave $U$, minus one half. By the theorem of
@edmonds1965maximum the inequalities $x(E[U]) \le (|U| - 1)/2$ for the odd sets $U$, together
with the degree constraints and nonnegativity, describe the matching polytope, and there are
exponentially many of them. @rothvoss2013matching proved that this cannot be repaired by
additional variables: the matrix of the slacks $(|\delta(U) \cap M| - 1)/2$ has nonnegative rank
$2^{\Omega(n)}$, so every extended formulation of the perfect matching polytope has exponential
size.

The paper of Braun and Pokutta extends this to approximations. It considers the matrix
$S^{+\varepsilon}$ in which every slack is increased by $\varepsilon/2$, which corresponds to
linear programs that approximate the matching problem within a factor $1 - \varepsilon/n$, and
proves that its nonnegative rank is still $2^{\Omega(n)}$ for every fixed $\varepsilon < 1$.
Hence the matching problem has no linear programming analogue of a fully polynomial-time
approximation scheme. The proof is information-theoretic. A nonnegative factorization with $r$
terms defines a random variable $\Pi$ with $r$ values, the seed, given which the row and the
column of the matrix are independent, and $\ln r$ is at least the information that the seed
has about the row and the column. This is the framework of common information of the entries
[Extended formulations: the core](../extended-formulations-core/index.md) and
[Common information and unique disjointness](../common-information-unique-disjointness/index.md)
[@braun2013common; @braun2017information]. The vertices are divided into blocks of constant
size, each block contributes a constant amount of information, and the contributions add up.

This entry proves the bound on the nonnegative rank for every $0 \le \varepsilon < 1$ and
derives the three claims of Theorem 3.1 of the paper from it. For $\varepsilon = 0$ the bound is
the one of Rothvoß, and the exponential extension complexity of the perfect matching polytope is
derived as well. The formal proof follows the paper step by step; the places where it is
organized differently are listed at the end. Entropies and mutual information are in nats.

## The slack matrix of the matching problem

Perfect matchings, crossing edges, the edges inside a set, the slack matrix $S^{+\varepsilon}$
and the matching problem on odd sets are used by other entries too. Their definitions, the
proofs of the two lemmas on parity and on the edges inside an odd set, and the relation between
the problem and its slack matrix are in the entry
[Extended formulations: the core](../extended-formulations-core/index.md).

```{prf:definition} Perfect matchings
:label: def-matching-relaxation-schemes-perfect-matching
:nonumber:

A perfect matching of the complete graph on a set $V$ of vertices is given by the map
$\mu \colon V \to V$ that sends every vertex to its partner. These maps are the involutions
without fixed points: $\mu(\mu(v)) = v$ and $\mu(v) \ne v$ for all $v$. The edges of the
matching are the pairs $\{v, \mu(v)\}$.
```

```{prf:definition} Crossing edges
:label: def-matching-relaxation-schemes-crossing
:nonumber:

For a set $U \subseteq V$, the number $|\delta(U) \cap M|$ of edges of the matching $M$ with
exactly one endpoint in $U$ is the number of vertices $v \in U$ with $\mu(v) \notin U$.
```

```{prf:definition} Edges inside a set
:label: def-matching-relaxation-schemes-inside-edges
:nonumber:

The number $|E[U] \cap M|$ of edges of $M$ with both endpoints in $U$ is half the number of
vertices $v \in U$ with $\mu(v) \in U$.
```

```{prf:lemma} Parity of the crossing edges
:label: lem-matching-relaxation-schemes-parity
:nonumber:

Let $M$ be a perfect matching and $U$ a set of vertices. Then $|\delta(U) \cap M|$ is odd if and
only if $|U|$ is odd. In particular a set of odd size is crossed by at least one edge.
```

The vertices of $U$ whose partner lies in $U$ are exchanged in pairs by $\mu$, so their number
is even, and the remaining vertices of $U$ are the endpoints of the crossing edges.

The matching problem $\mathrm{Matching}(n)$ of the paper (Definition 2.3) has the matchings of
$K_n$ as feasible solutions and an objective function $f_G(M) = |M \cap E(G)|$ for every graph
$G$ on the vertices. The lower bound uses only the perfect matchings and the complete graphs on
the odd sets $U$, for which $f_U(M) = |E[U] \cap M|$, and the following guarantees.

```{prf:proposition} The slack of an odd set
:label: prop-matching-relaxation-schemes-slack-entries
:nonumber:

Let $M$ be a perfect matching and $U$ a set of vertices of odd size. Then
$|E[U] \cap M| \le (|U| - 1)/2$, and for every $\varepsilon$

$$
\frac{|U| - 1 + \varepsilon}{2} - |E[U] \cap M|
  = \frac{|\delta(U) \cap M| - 1 + \varepsilon}{2} .
$$
```

Both statements follow from $|U| = 2\,|E[U] \cap M| + |\delta(U) \cap M|$ and the parity of the
crossing edges.

```{prf:definition} The slack matrix
:label: def-matching-relaxation-schemes-slack-matrix
:nonumber:

The matrix $S^{+\varepsilon}$ has a row for every perfect matching $M$ of the complete graph on
$V$, a column for every set $U \subseteq V$ of odd size, and the entries

$$
S^{+\varepsilon}_{M, U} = \frac{|\delta(U) \cap M| - 1 + \varepsilon}{2} .
$$
```

```{prf:definition} The matching problem on odd sets
:label: def-matching-relaxation-schemes-odd-sets
:nonumber:

The approximation problem $\mathrm{Matching}(n)^*_\varepsilon$ has the perfect matchings of the
complete graph on $n$ vertices as feasible solutions and an objective function
$f_U(M) = |E[U] \cap M|$ for every set $U$ of vertices of odd size, with the approximation
guarantee $f_U^* = (|U| - 1 + \varepsilon)/2$. Its formulation complexity
$\operatorname{fc}(\mathrm{Matching}(n)^*_\varepsilon)$ is the least number of inequalities of
a linear program with a point $x^M$ for every perfect matching and an affine function $w^U$ for
every odd set such that $w^U(x^M) = f_U(M)$ and $w^U \le f_U^*$ on the feasible region.
```

This is the formulation complexity of
[the core](../extended-formulations-core/index.md#def-extended-formulations-core-fc-lp) for
maximization, with the completeness guarantee $f_U^*$ and the soundness guarantee
$(|U| - 1)/2$, which every objective function satisfies by the proposition. The guarantee is
slightly weaker than the one of the approximation factor $1 - \varepsilon/(n - 1)$, because
$(|U| - 1)/(2 (1 - \varepsilon/(n - 1))) \le f_U^*$, and it makes the slack depend only on the
number of crossing edges: by the proposition the slack matrix of the problem is
$S^{+\varepsilon}$.

## The lower bound

```{prf:theorem} The nonnegative rank of the slack matrix
:label: thm-matching-relaxation-schemes-rank
:nonumber:

For every $0 \le \varepsilon < 1$ there are a constant $c > 0$ and a number $n_0$ such that for
every even $n \ge n_0$ the slack matrix $S^{+\varepsilon}$ of the complete graph on $n$ vertices
satisfies

$$
\operatorname{rank}_+ (S^{+\varepsilon}) \ge 2^{c n} .
$$
```

The formulation complexity of a problem is the LP rank of its slack matrix, which differs from
the nonnegative rank by at most one
([core](../extended-formulations-core/index.md#thm-extended-formulations-core-problem-factorization);
Theorem 2.8 of the paper). This gives the first claim of Theorem 3.1.

```{prf:theorem} Formulation complexity of the matching problem on odd sets, lower bound
:label: thm-matching-relaxation-schemes-odd-sets-lower
:enumerator: 3.1

For every $0 \le \varepsilon < 1$ there are a constant $c > 0$ and a number $n_0$ such that for
every even $n \ge n_0$

$$
\operatorname{fc}(\mathrm{Matching}(n)^*_\varepsilon) \ge 2^{c n} - 1 .
$$
```

```{prf:theorem} Formulation complexity of the matching problem on odd sets, upper bound
:label: thm-matching-relaxation-schemes-odd-sets-upper
:enumerator: 3.1

For every $\varepsilon \ge 0$ and every $n$,
$\operatorname{fc}(\mathrm{Matching}(n)^*_\varepsilon) \le 2^n$.
```

For the upper bound the slack matrix is nonnegative and has at most $2^n$ rows, one for every
objective function, and the nonnegative rank is at most the number of rows. The paper refers to
the description of the matching polytope by Edmonds for the upper bound $2^{O(n)}$; for the
problem on odd sets the trivial formulation suffices.

## The matching problem with all graphs

```{prf:definition} Matchings
:label: def-matching-relaxation-schemes-matching
:enumerator: 2.3

A matching of the complete graph on $V$ is given by the map $\mu \colon V \to V$ that sends
every matched vertex to its partner and fixes the other vertices. These maps are the involutions
of $V$.
```

```{prf:definition} The objective function of a graph
:label: def-matching-relaxation-schemes-value
:enumerator: 2.3

For a graph $G$ on $V$ and a matching $M$, the value $f_G(M) = |M \cap E(G)|$ is the number of
edges of $M$ that are edges of $G$: half the number of vertices that are adjacent in $G$ to
their partner.
```

```{prf:definition} The matching number
:label: def-matching-relaxation-schemes-matching-number
:nonumber:

The matching number $\mu(G)$ of a graph $G$ on $V$ is the supremum of the values $f_G(M)$ over
the matchings $M$ of the complete graph on $V$.
```

```{prf:proposition} The matching number is a maximum
:label: prop-matching-relaxation-schemes-matching-number
:nonumber:

Let $G$ be a graph on finitely many vertices. Then $f_G(M) \le \mu(G)$ for every matching $M$,
and $f_G(M) = \mu(G)$ for some matching $M$.
```

The edges of $M$ that are edges of $G$ form a matching of $G$, and every matching of $G$ is a
matching of the complete graph, so $\mu(G)$ is the usual matching number.

```{prf:definition} The matching problem
:label: def-matching-relaxation-schemes-matching-problem
:enumerator: 2.3

The matching problem $\mathrm{Matching}(n)$ has the matchings of the complete graph on $n$
vertices as feasible solutions and the objective function $f_G$ for every graph $G$ on these
vertices. For an approximation factor $0 < \rho \le 1$ the approximation guarantee of $f_G$ is
$\mu(G)/\rho$, and $\operatorname{fc}(\mathrm{Matching}(n), \rho)$ is the formulation complexity
of the resulting approximation problem: the least number of inequalities of a linear program
with a point $x^M$ for every matching and an affine function $w^G$ for every graph such that
$w^G(x^M) = f_G(M)$ and $w^G \le \mu(G)/\rho$ on the feasible region.
```

The complete graph on an odd set $U$ has matching number $(|U| - 1)/2$, and
$(|U| - 1)/(2 (1 - \varepsilon/n)) \le (|U| - 1 + \varepsilon)/2$ because $|U| \le n - 1$ when $n$
is even. So an LP formulation of the matching problem with approximation factor
$1 - \varepsilon/n$, restricted to the perfect matchings and the complete graphs on odd sets, is
an LP formulation of $\mathrm{Matching}(n)^*_\varepsilon$.

```{prf:proposition} The problem on odd sets is a subproblem
:label: prop-matching-relaxation-schemes-subproblem
:nonumber:

For $0 \le \varepsilon < 1$ and even $n \ge 2$,

$$
\operatorname{fc}(\mathrm{Matching}(n)^*_\varepsilon)
  \le \operatorname{fc}(\mathrm{Matching}(n), 1 - \varepsilon/n) .
$$
```

In the formalization this is a
[reduction](../extended-formulations-core/index.md#thm-extended-formulations-core-map-reduction)
of the core, with the map that sends an odd set to the complete graph on it and a perfect
matching to itself; the paper quotes Proposition 4.2 of @braun2014affine.

```{prf:theorem} Formulation complexity of the matching problem
:label: thm-matching-relaxation-schemes-matching-lower
:enumerator: 3.1

For every $0 \le \varepsilon < 1$ there are a constant $c > 0$ and a number $n_0$ such that for
every even $n \ge n_0$

$$
\operatorname{fc}(\mathrm{Matching}(n), 1 - \varepsilon/n) \ge 2^{c n} - 1 .
$$
```

A family of maximization problems has a fully polynomial-size relaxation scheme (Definition 2.5)
if $\operatorname{fc}(\mathcal{P}_n, 1 - \varepsilon) \le p(n, 1/\varepsilon)$ for a polynomial
$p$ and all $n$ and $\varepsilon > 0$. Every polynomial in two variables is bounded by
$C (n + 1/\varepsilon)^d$ for suitable numbers $C$ and $d$ when $n \ge 1$ and
$\varepsilon \le 1$, so the following statement excludes such a scheme for the matching problem.

```{prf:theorem} No fully polynomial-size relaxation scheme
:label: thm-matching-relaxation-schemes-no-fpsrs
:enumerator: 3.1

For all natural numbers $C$ and $d$ there are a number $n$ and an $0 < \varepsilon < 1$ with

$$
\operatorname{fc}(\mathrm{Matching}(n), 1 - \varepsilon) > C\, (n + 1/\varepsilon)^d .
$$
```

For the proof take the previous theorem with $\frac{1}{2}$ in place of $\varepsilon$ and the
approximation factor $1 - \frac{1}{2n}$: the lower bound $2^{cn} - 1$ exceeds
$C\, (3n)^d$ for large $n$.

## The perfect matching polytope

```{prf:definition} The adjacency matrix of a matching
:label: def-matching-relaxation-schemes-matching-point
:nonumber:

The adjacency matrix of a matching $M$ of the complete graph on $V$ is the $V \times V$ matrix
with the entry $1$ at $(a, b)$ if $\{a, b\}$ is an edge of $M$, and $0$ otherwise.
```

```{prf:definition} The perfect matching polytope
:label: def-matching-relaxation-schemes-polytope
:nonumber:

The perfect matching polytope of the complete graph on $V$ is the convex hull of the adjacency
matrices of its perfect matchings.
```

Usually the perfect matching polytope is the convex hull of the characteristic vectors
$\chi_M \in \mathbb{R}^E$ of the perfect matchings. The adjacency matrix has the entry
$\chi_M(\{a, b\})$ at $(a, b)$ and at $(b, a)$, so the two polytopes are images of each other
under linear maps and have the same extension complexity.

```{prf:theorem} Extension complexity of the perfect matching polytope
:label: thm-matching-relaxation-schemes-polytope
:nonumber:

There are a constant $c > 0$ and a number $n_0$ such that for every even $n \ge n_0$ the perfect
matching polytope of the complete graph on $n$ vertices has extension complexity at least
$2^{cn}$.
```

This is the theorem of @rothvoss2013matching. Every perfect matching $M$ satisfies
$x(\delta(U)) \ge 1$ for the odd sets $U$, where $x(\delta(U))$ is the sum of the entries
$x_{ab}$ with $a \in U$ and $b \notin U$, and the slack of the adjacency matrix of $M$ is
$|\delta(U) \cap M| - 1 = 2\, S^{+0}_{M, U}$. The nonnegative rank of a matrix of slacks of
finitely many points, two of them different, is at most the extension complexity of their
convex hull
([core](../extended-formulations-core/index.md#thm-extended-formulations-core-slack-lower-bound)).

## The common information of the slack matrix

The rest of the page describes the proof of the bound on the nonnegative rank. It goes through
the common information of the slack matrix given a condition, which is defined in the
[core](../extended-formulations-core/index.md#def-extended-formulations-core-common-info-given):
the infimum, over the nonnegative factorizations, of the information $I[M, U; \Pi \mid Z]$ that
the seed $\Pi$ of the factorization has about the row $M$ and the column $U$, given the
condition $Z$. It is at most the logarithm of the nonnegative rank
([core](../extended-formulations-core/index.md#thm-extended-formulations-core-common-info-le-log-rank);
Lemma 2.11 of the paper).

```{prf:definition} The canonical instance
:label: def-matching-relaxation-schemes-positions
:nonumber:

Let $q$ and $m$ be natural numbers. The canonical instance with $m$ blocks has $mq + 3$
positions: $q$ positions for each of the blocks $1, \dots, m$ and three positions of the root.
Every position consists of two vertices, one on the side $C$ and one on the side $D$.
```

The number $k$ of the paper is $q + 3$. Let $F$ denote the perfect matching that joins the two
vertices of every position. A frame is a permutation $\sigma$ of the positions: in the frame
$\sigma$ the position $p$ plays the role of $\sigma(p)$, so the frame decides which positions
form the root and which form the block $i$.

```{prf:definition} The matching of a frame
:label: def-matching-relaxation-schemes-frame-matching
:nonumber:

For a frame $\sigma$ and perfect matchings $t_1, \dots, t_m$ of the $2q$ vertices of a block,
$M_\sigma(t)$ is the perfect matching that consists of the three edges of $F$ at the root of the
frame and of the matching $t_i$ on the block $i$ of the frame.
```

```{prf:definition} The set of a frame
:label: def-matching-relaxation-schemes-frame-set
:nonumber:

For a frame $\sigma$ and bits $t'_1, \dots, t'_m$, the set $U_\sigma(t')$ consists of the three
vertices of the root of the frame on the side $C$ and of the $q$ vertices on the side $C$ of
every block $i$ of the frame with $t'_i = 1$.
```

The set $U_\sigma(t')$ has odd size if $q$ is even.

```{prf:definition} The condition
:label: def-matching-relaxation-schemes-condition
:nonumber:

The condition consists of a frame $\sigma$, coins $N_1, \dots, N_m$, and the event that the
pair of the row and the column is allowed: it is $(M_\sigma(t), U_\sigma(t'))$ for perfect
matchings $t_i$ of the blocks and bits $t'_i$ such that for every block $i$

- $t'_i = 0$ in case $N_i = 0$: the block does not meet the set, and
- $t_i$ has no edge between the two sides in case $N_i = 1$.

As a condition of the core it has one value for every frame and choice of coins, with the weight
$1$ at the allowed pairs and $0$ at the other pairs.
```

In the paper the frame is the partition $T$ together with the matching $H$, and the allowed
pairs form the event $E$. If a pair is allowed, exactly the three edges of the root cross
$U_\sigma(t')$, so the entry of the slack matrix is $(2 + \varepsilon)/2$.

```{prf:proposition} Common information of the slack matrix
:label: prop-matching-relaxation-schemes-common-info
:enumerator: 3.2

Let $q \ge 4$ be even and $0 \le \varepsilon < 1 - 4/(q + 3)$. Then there is a constant
$c_{q, \varepsilon} > 0$ such that for every $m$ the slack matrix $S^{+\varepsilon}$ of the
canonical instance with $m$ blocks satisfies

$$
C[S^{+\varepsilon} \mid \sigma, N, E] \ge c_{q, \varepsilon}\, m ,
$$

where the condition consists of the frame, the coins and the event that the pair is allowed.
```

For the proof let $S^{+\varepsilon} = TU$ be a nonnegative factorization with $r$ terms.
Consider the probability space of the tuples $(\sigma, N, t, t', \pi)$ with all pairs allowed
and $\pi \in \{1, \dots, r\}$, with probability proportional to

$$
T_{M_\sigma(t), \pi}\; U_{\pi, U_\sigma(t')} .
$$

The matching $M_\sigma(t)$ and the set $U_\sigma(t')$ determine $t$ and $t'$, so this is the
seed distribution of the factorization under the condition, with the row and the column written
as the pairs of the blocks. Summing over $\pi$ gives the constant $(2 + \varepsilon)/2$. Hence
the frame is uniformly distributed, and given the frame and the coins the pairs $(t_i, t'_i)$ of
the blocks are independent and uniformly distributed on the allowed pairs. The seed $\Pi$ is the
last coordinate. By the
[direct sum property](../extended-formulations-core/index.md#thm-extended-formulations-core-direct-sum),

$$
I[M, U; \Pi \mid \sigma, N, E] = I[t, t'; \Pi \mid \sigma, N]
  \;\ge\; \sum_{i = 1}^m I[t_i, t'_i; \Pi \mid \sigma, N] .
$$

It remains to show that every summand is at least a constant $c_{q, \varepsilon} > 0$, which is
done in the next sections. For the theorem on the nonnegative rank, the proposition gives
$r \ge e^{c_{q, \varepsilon} m}$ for the canonical instance, where $q$ is chosen so large that
$\varepsilon < 1 - 4/(q + 3)$. A set of $n$ vertices, $n$ even, contains the canonical instance
with $m = \lfloor (n - 6)/(2q) \rfloor$ blocks: the at most $2q - 2$ remaining vertices are
matched among themselves in a fixed way, which makes the slack matrix of the canonical instance
a submatrix of $S^{+\varepsilon}$. In the paper the remaining vertices form the block $L$ of the
partition.

## The local case

Fix a block $i$ and the coins of the other blocks. The block and the root have $k = q + 3$
positions, the local positions, and a frame of all positions restricts to them. Summing the
left factor over the allowed matchings of the other blocks, and the right factor over the
allowed bits of the other blocks, gives nonnegative numbers $a_\pi(\mu)$ for the perfect
matchings $\mu$ of the $2k$ local vertices and $b_\pi(u)$ for the sets $u$ of local positions
of odd size, taken on the side $C$, with

$$
\sum_\pi a_\pi(\mu)\, b_\pi(u) = \kappa\, \bigl( |\delta(u) \cap \mu| - 1 + \varepsilon \bigr)
$$

for a constant $\kappa > 0$, because the other blocks contribute no crossing edges. So the
block sees a factorization of a multiple of the slack matrix of the complete graph on $2k$
vertices. This is the reduction to the case $m = 1$ and $l = 0$ in the paper.

Composing the frame with a permutation of the local positions changes which three of them form
the root. For every set $s$ of three local positions choose such a permutation $\tau_s$ that
makes $s$ the root. The sum over all frames does not change when every frame is composed with
$\tau_s$, so the average over the frames of the information of the block is the average over
the frames and over the sets $s$. For a fixed frame the sides, the matching $F$ and the local
positions are fixed, and only the root $s$, the matching $H$ of the paper, varies. It remains to
bound, for a fixed frame, the average over $s$ of

$$
P[N_i = 0]\; I_0(s) + P[N_i = 1]\; I_1(s),
$$

where $I_0(s)$ and $I_1(s)$ are the mutual information of the pair of the block and the seed
for the two values of the coin. Write

- $\alpha_\pi(s, t) = a_\pi(m)$ for the matching $m$ that consists of the edges of $F$ at $s$
  and the matching $t$ on the other local positions,
- $\beta_\pi(s) = b_\pi(s)$ and $\gamma_\pi = b_\pi(C)$, where $C$ stands for all local positions,
- $\varphi_\pi = a_\pi(F)$, and $\psi_\pi(a, b) = a_\pi(m')$ for the matching $m'$ that arises
  from $F$ by replacing the two edges at the positions $a$ and $b$ by the edge between their
  vertices on the side $C$ and the edge between their vertices on the side $D$.

Up to normalization these are the conditional probabilities
$P[M = m \mid \Pi = \pi]$ and $P[U = u \mid \Pi = \pi]$ of the paper. Counting crossing edges
gives the identities

$$
\begin{aligned}
\sum_\pi \alpha_\pi(s, t)\, \beta_\pi(s) &= \kappa\, (2 + \varepsilon), &
\sum_\pi \varphi_\pi\, \gamma_\pi &= \kappa\, (k - 1 + \varepsilon), \\
\sum_\pi \alpha_\pi(s, t)\, \gamma_\pi &= \kappa\, (2 + \varepsilon), &
\sum_\pi \psi_\pi(a, b)\, \beta_\pi(s) &= \kappa\, \varepsilon ,
\end{aligned}
$$

the third for the matchings $t$ without edges between the sides and the fourth for
$a, b \in s$: the matching $m'$ and the set $s$ have exactly one crossing edge. Moreover
$\alpha_\pi(s, t) = \varphi_\pi$ if $t$ consists of edges of $F$, and for $a, b \notin s$ the
matching $m'$ contains the edges of $F$ at $s$, so $\psi_\pi(a, b)$ is one of the numbers
$\alpha_\pi(s, t)$. In the formalization the local case is proved for arrays of nonnegative
numbers with these properties.

## Good pairs carry little mass

Let $R$ be the set of perfect matchings of the block and $R_1$ the set of those without edges
between the sides, and let $0 < \delta < 1$. Following Definition 3.3 of the paper, a pair
$(\pi, s)$ is good for the matchings if every $\alpha_\pi(s, t)$ is within a factor
$1 \pm \delta$ of the average of the numbers $\alpha_\pi(s, t')$ over $t' \in R$, and good for
the sets if $\beta_\pi(s)$ is within a factor $1 \pm \delta$ of
$(\beta_\pi(s) + \gamma_\pi)/2$. It is good if it is both, and bad otherwise. The mass of a pair
is the average of $\alpha_\pi(s, t)\, \beta_\pi(s)$ over $t \in R_1$; the total mass of the
pairs with a fixed $s$ is $\kappa\, (2 + \varepsilon)$.

In a good pair any two of the numbers $\alpha_\pi(s, t)$ differ by at most the factor
$(1 + \delta)/(1 - \delta)$, and so do $\beta_\pi(s)$ and $\gamma_\pi$. Fix $\pi$ and consider
the sets $s$ for which $(\pi, s)$ is good.

- If $s$ has two common elements with every other such set, then
  $\alpha_\pi(s, t) \le \frac{1 + \delta}{1 - \delta}\, \varphi_\pi$ and
  $\beta_\pi(s) \le \frac{1 + \delta}{1 - \delta}\, \gamma_\pi$, so the mass of $(\pi, s)$ is at
  most $\bigl( \frac{1 + \delta}{1 - \delta} \bigr)^2 \varphi_\pi \gamma_\pi$.
- Otherwise there is such a set $s'$ with at most one common element with $s$, and two positions
  $a, b \in s \setminus s'$. As $\psi_\pi(a, b)$ is one of the numbers $\alpha_\pi(s', t)$ and
  $(\pi, s')$ is good, $\varphi_\pi \le \frac{1 + \delta}{1 - \delta}\, \psi_\pi(a, b)$, so the
  mass of $(\pi, s)$ is at most
  $\bigl( \frac{1 + \delta}{1 - \delta} \bigr)^2 \psi_\pi(a, b)\, \beta_\pi(s)$.

The sets of the first kind are few by the following case of the Erdős–Ko–Rado theorem
[@erdos1961intersection, Theorem 2], which has a short direct proof: either all members of the
family contain a common pair, or all of them lie in a common set of four elements.

```{prf:lemma} Triples with two common elements
:label: lem-matching-relaxation-schemes-triples
:nonumber:

Let $\mathcal{F}$ be a family of three-element subsets of a set with $k \ge 6$ elements such
that any two different members of $\mathcal{F}$ have at least two common elements. Then
$|\mathcal{F}| \le k - 2$.
```

Summing over the sets $s$ and the seeds $\pi$ and using the identities, the good pairs have mass
at most

$$
\Bigl( \frac{1 + \delta}{1 - \delta} \Bigr)^2 \kappa\,
  \Bigl( (k - 2)(k - 1 + \varepsilon) + 3 \varepsilon \tbinom{k}{3} \Bigr),
$$

while all pairs together have mass $\kappa\, (2 + \varepsilon) \binom{k}{3}$. Since
$(k - 2)/\binom{k}{3} = 6/(k (k - 1))$, the bad pairs have at least the fraction
$\theta/(2 + \varepsilon)$ of the mass, for some $\theta > 0$, as soon as

$$
\frac{6\, (k - 1 + \varepsilon)}{k\, (k - 1)} + 3 \varepsilon < 2 + \varepsilon
$$

and $\delta$ is small enough. This holds if $(1 - \varepsilon)\, k > 4$, the condition
$\varepsilon < 1 - 4/k$ of Proposition 3.2 of the paper, and for every $\varepsilon < 1$ there
is a suitable $q$.

## Bad pairs carry information

The paper bounds the information of the bad pairs by Pinsker's inequality (Lemma 2.2). The
formalization uses the following inequality instead, which follows from
$\ln y \le 2 (\sqrt{y} - 1)$ and needs no total variation distance.

```{prf:lemma} Mutual information and square roots
:label: lem-matching-relaxation-schemes-sqrt
:nonumber:

Let $X$ and $Y$ be random variables with finitely many values. Then

$$
I[X; Y] \ge \sum_{x, y} \Bigl( \sqrt{P[X = x, Y = y]} - \sqrt{P[X = x]\, P[Y = y]} \Bigr)^2 .
$$
```

If the coin shows $0$, the set is the root and the matching of the block is uniformly
distributed on $R$. For a pair $(\pi, s)$ that is bad for the matchings some probability
$P[t, \pi]$ differs from $P[t]\, P[\pi]$ by more than the factor $1 \pm \delta$, and then the
corresponding term of the sum is at least $\delta^2 P[t]\, P[\pi]/9$. If the coin shows $1$, the
bit of the block is uniformly distributed, and the same argument applies to the pairs that are
bad for the sets, after passing from the pair of the block to its bit, which does not increase
the mutual information. Altogether

$$
\frac{1}{\binom{k}{3}} \sum_s \Bigl( |R|\; I_0(s) + 2\, |R_1|\; I_1(s) \Bigr)
  \ge \frac{\delta^2\, |R_1|\, \theta}{18\, |R|\, (2 + \varepsilon)},
$$

where $|R|$ and $2 |R_1|$ are the numbers of allowed pairs of a block for the two values of the
coin, and division by $|R| + 2 |R_1|$ gives the constant $c_{q, \varepsilon}$.

:::{admonition} Stronger than the paper
:class: tip

- **Theorem 3.1.** The lower bounds hold for $0 \le \varepsilon \lt 1$
  ([](#thm-matching-relaxation-schemes-rank),
  [](#thm-matching-relaxation-schemes-odd-sets-lower)); the paper states the theorem for
  $0 \lt \varepsilon \lt 1$. The case $\varepsilon = 0$ contains the theorem of
  @rothvoss2013matching on the perfect matching polytope
  ([](#thm-matching-relaxation-schemes-polytope)), which is therefore machine-checked as well.
:::

:::{note}
**Differences from the paper.**
- The theorem on the nonnegative rank includes $\varepsilon = 0$, the case of Rothvoß. It is
  stated in the form $2^{cn}$ for $n \ge n_0$ instead of $2^{\Omega(n)}$, and the lower bound of
  Theorem 3.1 in the form $2^{cn} - 1$.
- In the paper the partition $T$ of all vertices is uniformly distributed. Here the two sides
  and the matching $F$ are fixed and only the assignment of the positions to the blocks and the
  root varies, which is all the local case uses. Proposition 3.2 is stated for this condition
  and for the canonical instance, where no vertices are left over ($l = 0$ in the paper); for
  the bound on the nonnegative rank the canonical instance is a submatrix.
- Seeds have finitely many values, as in the core: the common information is an infimum over
  nonnegative factorizations with finitely many terms.
- Pinsker's inequality is replaced by the inequality with square roots, and the upper bound for
  the first kind of good pairs is proved directly instead of quoting the Erdős–Ko–Rado theorem.
  The constants differ from those of the paper.
- The parameter $k$ of the paper is $q + 3$, with $q \ge 4$ even.
- Perfect matchings are involutions without fixed points, and the slack matrix has the perfect
  matchings as rows, as $S^{+\varepsilon}_{M, U}$ is written in the paper. The nonnegative rank
  does not depend on this choice.
- Entropies are in nats.
- Matchings are involutions, with the unmatched vertices as fixed points, and the objective
  functions of the matching problem are indexed by the graphs on all vertices. A graph on a
  subset of the vertices, as in Definition 2.3, has the same objective function as the graph
  with the remaining vertices added as isolated vertices.
- The lower bounds of Theorem 3.1 hold for $\varepsilon = 0$ too, where the second claim is
  about exact formulations. The upper bound $2^{O(n)}$ of the second claim is not formalized.
- The nonexistence of a relaxation scheme is stated for bounds $C (n + 1/\varepsilon)^d$ in
  place of polynomials in $n$ and $1/\varepsilon$.
:::

## Coverage

- **Covered.** Proposition 3.2, the lower bound on the common information of $S^{+\varepsilon}$
  given the condition, and the resulting lower bound on the nonnegative rank; Theorem 3.1 with
  its three claims,
  $\operatorname{fc}(\mathrm{Matching}(n)^*_\varepsilon) = 2^{\Theta(n)}$, the lower bound for
  $\operatorname{fc}(\mathrm{Matching}(n), 1 - \varepsilon/n)$ and the nonexistence of a fully
  polynomial-size relaxation scheme; the matching problem of Definition 2.3 and the identity for
  the entries of $S^{+\varepsilon}$ of Section 2.3.3; the theorem of Rothvoß on the perfect
  matching polytope as the case $\varepsilon = 0$.
- **In the core.** Theorem 2.8 (the factorization theorem for formulation complexity),
  Lemma 2.11 (factorizations are seeds) and the reductions between problems are part of
  [Extended formulations: the core](../extended-formulations-core/index.md).
- **Not covered.** The upper bound $2^{O(n)}$ for the matching problem with all graphs and the
  polynomial-size relaxation scheme of Example 2.6, which rest on the description of the
  matching polytope by Edmonds; Pinsker's inequality (Lemma 2.2), which the formal proof does
  not use; Proposition 3.2 for instances with left-over vertices.

## The formal statements at a glance

```{include} ../_generated/verification/matching-relaxation-schemes.md
```
