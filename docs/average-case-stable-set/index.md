---
title: "Average case polyhedral complexity of the maximum stable set problem [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/average-case-stable-set.md
```

:::{note}
This entry formalizes results of the paper *Average case polyhedral complexity of the maximum
stable set problem* by Gábor Braun, Samuel Fiorini and Sebastian Pokutta [@braun2016average],
for both models of the paper. For the non-uniform model and the random graph $G(n, p)$:
Lemma 4.1 bounds the average degree of the induced subgraphs of a subdivided clique, Lemma 4.2
bounds the formulation complexity of the stable set problem of every graph that contains a
subdivided clique as an induced subgraph, and Lemma 4.3 bounds the probability that $G(n, p)$
has no induced copy of a given sparse graph. Together they give a lower bound for $G(n, p)$ for
every choice of the subdivision, and Main Theorem 4.4 chooses the subdivision for three ranges
of $p$, with Corollary 4.5 for special values of $p$. Theorem 4.6 is the upper bound. For the
uniform model and a random family of graphs: Lemma 3.2, Main Theorem 3.1 and Corollary 3.3. The
asymptotic statements of the paper are given with explicit quantifiers and constants. The entry
builds on [Extended formulations: the core](../extended-formulations-core/index.md) and on
[Common information and unique disjointness](../common-information-unique-disjointness/index.md).
Numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Proof of Corollary 3.3.** The last line of the proof states the bound
$2^{\Omega(n^{1 - \varepsilon})}$. The exponent computed there is of the order
$n / ((1 + \rho) \log n)$, which for $\rho = n^{1 - \varepsilon} / \log n$ is of the order
$n^{\varepsilon}$; so the bound is $2^{\Omega(n^{\varepsilon})}$, as in the statement of the
corollary.

**Proof of Lemma 4.1.** The proof takes an induced subgraph of maximum average degree, notes
that its average degree is at least $3/2$, and concludes that it has no vertex of degree at most
one, because deleting such a vertex would increase the average degree. Deleting a vertex of
degree one increases the average degree only if it is larger than $2$: for $T = K_2$ the
induced subgraph of maximum average degree is the whole path, with two vertices of degree one.
The argument is correct when the maximum is larger than $2$, and otherwise the bound of the
lemma holds trivially, so the lemma is not affected. The formal proof is a different one.

**Proof of Lemma 4.2.** The stable set $S(b)$ is described as alternating along the two halves
of every path $P_{ij}$, "with one exception: if both $i, j \in b$ then we drop either $u_{ij}$
or $v_{ij}$". For $i, j \in b$ the alternation selects neither of the two middle vertices, since
they are at odd distance $\ell + 1$ from their ends, and there is nothing to drop; there are
$\ell$ inner vertices of the path in $S(b)$. Both middle vertices are selected when neither $i$
nor $j$ is in $b$, and this is the case in which one of them has to be dropped, as in the first
row of Figure 3 of the paper. The counting formulas of the proof are those of the corrected
description, and this is what is formalized.

**Proof of Lemma 4.3.** The last display of the proof bounds
$\binom{v}{k} \binom{n - v}{v - k} / \binom{n}{v}$ by
$\frac{1}{k!} \bigl(\frac{v}{n - v}\bigr)^k$. The step before it gives
$\binom{v}{k}^2\, k! / (n - v)^k$, which is at most
$\frac{1}{k!} \bigl(\frac{v^2}{n - v}\bigr)^k$, and the printed bound is false in general: for
$v = 4$, $k = 2$ and $n = 100$ the left side is about $0.0070$ and the printed bound is about
$0.0009$. The main computation of the proof uses the bound with $v^2$, so the lemma is not
affected.

**Proof of Main Theorem 4.4.** Three steps are not correct as printed; the theorem is not
affected. First, the opening display bounds the probability of
$\operatorname{fc}(\mathrm{STAB}(G(n, p))) \ge 2^{t \log(3/2)}$ from below by the probability
that $G(n, p)$ contains $K_t^\sim$; Lemma 4.2 gives $(3/2)^t - 2$ and not $(3/2)^t$. Second, its
last line replaces $(1 - p)^{-v}$ by $(1 + o(1))\, e^{p v}$ "if $v = o(n)$". This needs
$p^2 v \to 0$: for $p = 1/2$ the first is $2^v$ and the second $e^{v/2}$. In parts (ii) and
(iii) indeed $p^2 v \to 0$, in part (i) not always. Third, the number of vertices of the gadget
is given as $t + 3 \binom{t}{2}$ for $\ell = 0$ and as $t + (2 \ell + 3) \binom{t}{2}$ in
general; it is $t + (2 \ell + 2) \binom{t}{2}$, as at the beginning of Section 4. The formal
proof takes $t$ larger by three, uses $(1 - p)^{-1} \le e^{p (1 + 2 p)}$ for $p \le 1/2$, and in
part (i) treats the values of $p$ that are bounded away from zero by the bound of the
formulation complexity by the number of vertices.

**Proof of Corollary 4.5.** For (16) the proof takes $p = n^{-1 + \varepsilon}$ and
$\delta = \sqrt{\varepsilon}\, \ln^{-1} n$ in (13). The statement has $p = n^{-\varepsilon}$, and
its exponent $n^{(1 - \varepsilon)/4} / \ln n$ comes from (13) for
$\delta = \sqrt{\varepsilon / \ln n}$; with the printed $\delta$ the exponent would be
$n^{(1 - \varepsilon)/4} / \ln^{3/2} n$. For (18) the proof shows that the exponent in (11) exceeds
$\delta^{-1/2} \ln n$, which gives the bound
$(3/2)^{\delta^{-1/2} \ln n} = n^{\delta^{-1/2} \ln(3/2)}$, with the natural logarithm. The printed
bound $n^{\delta^{-1/2} \log(3/2)}$, with the binary logarithm as in $2^{t \log(3/2)} = (3/2)^t$,
is larger and does not follow from the argument: it would need $c \ge 1/\ln 2 \approx 1.44$ in
part (i) of the main theorem. The formal statement has $n^{c \ln(3/2)/\sqrt{\delta}}$ for every
$c < \sqrt{2}$.
:::

The paper studies how many inequalities a linear program needs for random instances of the
maximum stable set problem, in two models. In the *uniform* model one linear program has to
work for a whole family of graphs, which enter only through the objective function. In the
*non-uniform* model the graph $G$ is fixed and the linear program may depend on it; the
objective functions are those of the induced subgraphs of $G$. The lower bounds in the
non-uniform model for the random graph $G(n, p)$ have two parts: a subdivision of a clique
$K_t$ occurs in $G(n, p)$ as an induced subgraph with high probability, and a graph with such
an induced subgraph has formulation complexity at least $(3/2)^t - 2$. This entry contains both
parts, their combination for an arbitrary subdivision, and the choice of the subdivision for
the three ranges of $p$ of the paper. The upper bound of the paper comes from the number of
stable sets of $G(n, p)$. For the uniform model the paper takes a random family of graphs, each
graph on a subset of $[n]$ being included with probability $p$; the family is likely to contain
a graph of small stability number on every large set of vertices, and this puts a shifted
matrix of unique disjointness into the slack matrix. The sections below follow the order of
the proofs for the non-uniform model; the uniform model comes last.

## The stable set problem of a graph

The stable set problem of a graph $G$ in the non-uniform model (Definition 2.10) has the stable
sets of $G$ as feasible solutions and one objective function $f_H(S) = |S \cap V(H)|$ for
every induced subgraph $H$ of $G$, with the guarantee $f_H^* = \alpha(H)$. This is the
[independent set problem](../extended-formulations-core/index.md#def-extended-formulations-core-fc-independent-set)
of the core with factor $\rho = 1$, and $\operatorname{fc}(\mathrm{STAB}(G))$ denotes its
formulation complexity. By the
[factorization theorem for problems](../extended-formulations-core/index.md#thm-extended-formulations-core-problem-factorization)
it is the LP rank of the slack matrix, with the entries $\alpha(H) - |S \cap V(H)|$.

```{prf:proposition} Few stable sets
:label: prop-average-case-stable-set-few-stable-sets
:nonumber:

The formulation complexity of the stable set problem of a finite graph is at most the number of
its stable sets.
```

The slack matrix has one column for every stable set. In the proof of Theorem 4.6 this is the
step from a bound on the stability number of $G(n, p)$ to an upper bound on the formulation
complexity.

```{prf:proposition} The number of vertices is a lower bound
:label: prop-average-case-stable-set-vertices-lower-bound
:nonumber:

The formulation complexity of the stable set problem of a graph with $n$ vertices is at least
$n$.
```

On the rows of the one-element sets $\{i\}$, the column of the empty stable set minus the
column of the stable set $\{j\}$ is the $j$-th unit vector, and the shift of an LP
factorization cancels in the difference. So an LP factorization with $r$ terms factors the
identity matrix of size $n$ through $\mathbb{R}^r$, and $n \le r$. The paper uses this bound in
the proof of Main Theorem 4.4, to dispose of the cases in which the subdivision would be
small.

## The gadget

```{prf:definition} The vertices of the gadget
:label: def-average-case-stable-set-gadget-vertex
:nonumber:

For natural numbers $t$ and $\ell$, the gadget has the vertices $1, \dots, t$ of the complete
graph $K_t$ and, for every ordered pair $(i, j)$ of different vertices, $\ell + 1$ further
vertices $w_{ij}^1, \dots, w_{ij}^{\ell + 1}$.
```

```{prf:definition} The gadget
:label: def-average-case-stable-set-gadget
:nonumber:

The *gadget* $K_t^\sim$ is the graph on these vertices in which $i$ is adjacent to
$w_{ij}^1$, the vertex $w_{ij}^s$ is adjacent to $w_{ij}^{s+1}$, and $w_{ij}^{\ell + 1}$ is
adjacent to $w_{ji}^{\ell + 1}$. It is the subdivision of $K_t$ in which every edge $ij$ is
replaced by a path $P_{ij}$ with $2 \ell + 3$ edges; the vertices $u_{ij} = w_{ij}^{\ell+1}$ and
$v_{ij} = w_{ji}^{\ell + 1}$ are the two middle vertices of the path.
```

Dividing every path into the half that starts at $i$ and the half that starts at $j$ avoids
choosing a direction for the edges of $K_t$.

```{prf:proposition} The size of the gadget
:label: prop-average-case-stable-set-gadget-card
:nonumber:

The gadget has $t + (\ell + 1)\, t (t - 1)$ vertices.
```

```{prf:proposition} The stability number of the gadget
:label: prop-average-case-stable-set-gadget-stability
:nonumber:

For even $\ell$ and $t \ge 1$,
$\alpha(K_t^\sim) = 1 + (\ell + 1) \binom{t}{2}$.
```

This is equation (10) of the paper for $T = K_t$. On a path $P_{ij}$ a stable set has at most
$\ell + 1$ inner vertices, and at most $\ell$ if it contains both $i$ and $j$: the $2 \ell + 2$
inner vertices form $\ell + 1$ adjacent pairs, and without the neighbours of $i$ and $j$ the
remaining $2 \ell$ form $\ell$ adjacent pairs. So a stable set with $x$ vertices of $K_t$ has
at most $x + (\ell + 1) \binom{t}{2} - \binom{x}{2} \le 1 + (\ell + 1) \binom{t}{2}$ vertices.

```{prf:lemma} The average degree of the gadget
:label: lem-average-case-stable-set-gadget-average-degree
:enumerator: 4.1

Every induced subgraph of $K_t^\sim$ has average degree at most $2 + 1/(\ell + 1)$.
```

Let every edge distribute the weight $2 \ell + 2$ to its two ends: on a path
$i = x_0, x_1, \dots, x_{2 \ell + 3} = j$ the edge between $x_m$ and $x_{m+1}$ gives $m$ to
$x_m$ and $2 \ell + 2 - m$ to $x_{m+1}$. The vertices $i$ and $j$ receive nothing, and an inner
vertex $x_m$ receives $(2 \ell + 3 - m) + m = 2 \ell + 3$ from its two edges. For a set $S$ of
vertices, the edges inside $S$ distribute $(2 \ell + 2)\, |E(S)|$ to vertices of $S$, each of
which receives at most $2 \ell + 3$. So $(2 \ell + 2)\, |E(S)| \le (2 \ell + 3)\, |S|$, which
is the claim; the definition of the average degree of the induced subgraphs is given
[below](#def-average-case-stable-set-avg-degree). The subdivision $T^\sim$ of a graph $T$ with
$t$ vertices is an induced subgraph of $K_t^\sim$, so the bound holds for all its induced
subgraphs as well.

## The lower bound

```{prf:lemma} A gadget gives a lower bound
:label: lem-average-case-stable-set-gadget-lower-bound
:enumerator: 4.2

Let $\ell$ be even. If a graph $G$ contains $K_t^\sim$ as an induced subgraph, then

$$
\operatorname{fc}(\mathrm{STAB}(G)) \ge \Bigl(\frac{3}{2}\Bigr)^{t} - 2 .
$$
```

For $b \subseteq [t]$ let $S(b)$ be the stable set of the gadget that contains $b$; on a half
path that starts at $i \in b$ the vertices $w_{ij}^s$ with $s$ even; and on a half path that
starts at $i \notin b$ those with $s$ odd, except that of the two middle vertices of a path with
both ends outside $b$ only one is taken. For $a \subseteq [t]$ consider two induced subgraphs:
the gadget of the vertices of $a$, and the matching formed by the middle vertices of its paths.
Their stability numbers are $1 + (\ell + 1) \binom{|a|}{2}$, for $a \ne \emptyset$, and
$\binom{|a|}{2}$, and $S(b)$ has $|a \cap b| + (\ell + 1) \binom{|a|}{2} - \binom{|a \cap b|}{2}$
vertices in the first and $\binom{|a|}{2} - \binom{|a \cap b|}{2}$ in the second. So the sum of
the two rows of the slack matrix for $a$ has the entry

$$
1 - |a \cap b| + 2 \binom{|a \cap b|}{2} = (1 - |a \cap b|)^2
$$

in the column of $S(b)$: the matrix of unique disjointness, without the row of the empty set.

Now let the slack matrix have an LP factorization with $r$ terms. Every pair $(a, b)$ of
disjoint sets with $a \ne \emptyset$ has the entry $1$, so one of the $r$ terms, or the shift,
is positive at the two rows of $a$ and the column of $S(b)$. The pairs with the same term form
a set of pairs of disjoint sets in which no $a$ meets a $b$ in exactly one element, so there are
at most $2^t$ of them by the
[lemma on sets of disjoint pairs](../extended-formulations-core/index.md#lem-extended-formulations-core-disjoint-pairs)
of the core. There are $3^t - 2^t$ such pairs, hence $(r + 1)\, 2^t \ge 3^t - 2^t$.

## Induced copies in the random graph

In the binomial random graph $G(n, p)$ each of the $\binom{n}{2}$ pairs of vertices is an edge
with probability $p$, independently of the others. Formally it is the measure
`SimpleGraph.binomialRandom V p` of Mathlib on the graphs with a finite vertex set $V$, which
gives a graph with $m$ edges the probability $p^m (1 - p)^{\binom{n}{2} - m}$.

```{prf:definition} Average degree of the induced subgraphs
:label: def-average-case-stable-set-avg-degree
:nonumber:

All induced subgraphs of a graph $H$ have *average degree at most $d$* if
$2\, |E(H[S])| \le d\, |S|$ for every finite set $S$ of vertices of $H$.
```

```{prf:definition} The ratio
:label: def-average-case-stable-set-existence-ratio
:nonumber:

For natural numbers $m$ and $v$ and real numbers $d$ and $p$,

$$
g(m, v, d, p) = \frac{v^2\, p^{-d/2}\, (1 - p)^{-v/2}}{m} .
$$
```

```{prf:lemma} The second moment lemma
:label: lem-average-case-stable-set-second-moment
:enumerator: 4.3

Let $H$ be a graph with $v$ vertices all of whose induced subgraphs have average degree at most
$d$, let $0 < p < 1$ and $v < n$, and let $g = g(n - v, v, d, p)$. Then

$$
\mathbb{P}\bigl[ H \text{ is not an induced subgraph of } G(n, p) \bigr] \le c_0\, g^2,
\qquad c_0 = \frac{e^{2 w}}{2},
$$

where $w$ is the positive number with $w e^{w} = 1/\sqrt{2}$.
```

```{prf:proposition} The second moment lemma, with the exponential
:label: prop-average-case-stable-set-second-moment-exp
:nonumber:

Let $H$, $v$, $d$ and $p$ be as in the lemma, let $n \ge 1$ and $g = g(n, v, d, p)$. Then

$$
\mathbb{P}\bigl[ H \text{ is not an induced subgraph of } G(n, p) \bigr]
\le \frac{g^2 e^{g}}{2} .
$$
```

```{prf:proposition} The constant
:label: prop-average-case-stable-set-lambert-constant
:nonumber:

There is exactly one positive number $w$ with $w e^{w} = 1/\sqrt{2}$, and
$c_0 = e^{2 w}/2 < 5/4$.
```

The number $w$ is the value $W(1/\sqrt{2})$ of the Lambert function, and $c_0 \approx 1.23$.

The proof is the second moment method, for labelled copies. For an injective map $f$ from the
vertices of $H$ to $[n]$ let $X_f$ be the indicator of the event that $f$ is an induced copy:
$f(x)$ and $f(y)$ are adjacent in the random graph exactly if $x$ and $y$ are adjacent in $H$.
The event prescribes the $\binom{v}{2}$ pairs inside the image of $f$, so
$\mathbb{E}[X_f] = \pi = p^{e} (1 - p)^{\binom{v}{2} - e}$ with $e = |E(H)|$. The sum $X$ of
the $X_f$ over the $N = n (n - 1) \cdots (n - v + 1)$ injective maps has
$\mathbb{E}[X] = N \pi$, and

$$
\mathbb{P}[X = 0]\, (N \pi)^2 \le \operatorname{Var}[X]
= \sum_{f, f'} \bigl( \mathbb{E}[X_f X_{f'}] - \pi^2 \bigr) .
$$

For two maps $f$ and $f'$ let $K$ be the set of the vertices of $H$ that $f'$ sends into the
image of $f$, and $k = |K|$. Dropping the conditions of $f'$ on the pairs inside the image of
$f$ leaves a product of independent conditions, so
$\mathbb{E}[X_f X_{f'}] \le \pi^2 p^{-a} (1 - p)^{-b}$, where $a$ is at most the number of
edges of $H$ inside $K$ and $b$ at most the number of the other pairs inside $K$. By the
hypothesis $a \le d k / 2$, and $b \le \binom{k}{2} \le k v / 2$. Hence
$\mathbb{E}[X_f X_{f'}] \le \pi^2 \rho^k$ with $\rho = p^{-d/2} (1 - p)^{-v/2}$, and for
$k \le 1$ there are no pairs inside $K$ and the covariance is not positive. With $\rho^k \le
\sum_{T \subseteq K,\, |T| \ge 2} \rho^{|T|}$ for $k \ge 2$,

$$
\mathbb{P}[X = 0]\, N^2 \le \sum_{f} \sum_{|T| \ge 2} \rho^{|T|}\,
\bigl| \{ f' : f'(T) \subseteq f(V(H)) \} \bigr|
= N \sum_{j = 2}^{v} \binom{v}{j} \rho^{j}\, v^{\underline{j}}\, (n - j)^{\underline{v - j}} ,
$$

where $m^{\underline{j}} = m (m - 1) \cdots (m - j + 1)$: a set $T$ of $j$ vertices can be
mapped into the image of $f$ in $v^{\underline{j}}$ ways, and each of them extends to
$(n - j)^{\underline{v - j}}$ injective maps. Since $N = n^{\underline{j}}\,
(n - j)^{\underline{v - j}}$ and $v^{\underline{j}} / n^{\underline{j}} \le (v/n)^j$, the term
for $j$ is at most $N \binom{v}{j} (\rho v / n)^j \le N g^j / j!$ with $g = g(n, v, d, p)$,
and $\sum_{j \ge 2} g^j / j! \le g^2 e^{g} / 2$.

For the lemma, the ratio with the denominator $n - v$ is the larger one. If it is at most
$2 w$, then $e^{g} \le e^{2 w}$; otherwise $c_0 g^2 > c_0 (2 w)^2 = 2 (w e^{w})^2 = 1$.

## Lower bounds for the random graph

Lemmas 4.1, 4.2 and 4.3 together give the first display of the proof of Main Theorem 4.4.

```{prf:proposition} The lower bound for a given gadget
:label: prop-average-case-stable-set-random-lower-bound
:nonumber:

Let $\ell$ be even, $0 < p < 1$ and $n \ge 1$, and let
$g = g\bigl(n,\; t + (\ell + 1)\, t (t - 1),\; 2 + \tfrac{1}{\ell + 1},\; p\bigr)$. Then

$$
\mathbb{P}\Bigl[ \operatorname{fc}(\mathrm{STAB}(G(n, p))) < \bigl(\tfrac{3}{2}\bigr)^{t} - 2
\Bigr] \le \frac{g^2 e^{g}}{2} .
$$
```

The formulation complexity is a natural number or infinite, so it is below a real number
exactly if it is below the ceiling of this number, and the events are stated in this form. Main
Theorem 4.4 chooses $t$ and $\ell$ in terms of $n$ and $p$ for three ranges of $p$ and
estimates $g$.

```{prf:theorem} Large $p$
:label: thm-average-case-stable-set-random-dense
:enumerator: 4.4 (i)

Let $0 < c < \sqrt{2}$. For every $\eta > 0$ there is $M_0$ such that for all $n$ and all
$p \in (0, 1]$ with $n p^4 \ge M_0$,

$$
\mathbb{P}\Bigl[ \operatorname{fc}(\mathrm{STAB}(G(n, p))) <
\bigl(\tfrac{3}{2}\bigr)^{c \sqrt{\ln(n p^4)/p}} \Bigr] \le \eta .
$$
```

```{prf:theorem} Small $p$
:label: thm-average-case-stable-set-random-middle
:enumerator: 4.4 (ii)

There are constants $C$ and $p_0 > 0$ such that for all $n \ge 1$ and all $0 < p \le p_0$,

$$
\mathbb{P}\Bigl[ \operatorname{fc}(\mathrm{STAB}(G(n, p))) <
\bigl(\tfrac{3}{2}\bigr)^{1/\sqrt{p \ln(1/p)}} \Bigr] \le \frac{C}{(n p^3)^2} .
$$
```

```{prf:theorem} Very small $p$
:label: thm-average-case-stable-set-random-sparse
:enumerator: 4.4 (iii)

For every $c > 0$ there are $C$ and $n_0$ such that for all $n \ge n_0$, all $p > 0$ with
$p \le c / \sqrt[3]{n}$ and all $0 < \delta < 1$,

$$
\mathbb{P}\Bigl[ \operatorname{fc}(\mathrm{STAB}(G(n, p))) <
\bigl(\tfrac{3}{2}\bigr)^{\delta \sqrt{\sqrt{p n}/\ln(1/p)}} \Bigr] \le C\, \delta^8 .
$$
```

In all three parts the gadget has $t = \lceil x \rceil + 3$ for the exponent $x$ of the
theorem; then $(3/2)^t - 2 \ge (3/2)^x$. The probability of failure is at most $g^2 e^{g}/2$,
which is at most $2 g^2$ if $g \le 1$; so it is at most $2 g^2$ always.

In part (i) the gadget has $\ell = 0$ and therefore $t^2$ vertices. Let $L = \ln(n p^4)$ and
$c < c_1 < \sqrt{2}$. For large $L$ we have $t \le c_1 \sqrt{L/p}$, and with
$p^{-3/2} \le p^{-2}$, with $(1 - p)^{-1} \le e^{p (1 + 2 p)}$ for $p \le 1/2$ and with
$n = e^{L}/p^4$,

$$
g \le \frac{t^4\, p^{-2}\, e^{t^2 p (1 + 2 p)/2}}{n}
\le c_1^4 L^2 e^{(c_1^2 (1 + 2 p) - 2) L/2} .
$$

For $p \le \varepsilon_0$ with $c_1^2 (1 + 2 \varepsilon_0) < 2$ this tends to zero as
$L \to \infty$, uniformly in $p$. For $p > \varepsilon_0$ the exponent of the theorem is at most
$c \sqrt{\ln n / \varepsilon_0}$, so the bound is below $n$ for large $n$, and the formulation
complexity is at least $n$.

In parts (ii) and (iii) the gadget has $\ell = 2 \lceil \ln(1/p)/2 \rceil$. Then
$p^{-d/2} \le \sqrt{e}/p \le 2/p$, and for $p \le 1/4$ and $x \ge 1$ the gadget has at most
$w = 100 \ln(1/p)\, x^2$ vertices and $g \le w^2\, (2/p)\, e^{p w}/n$. In part (ii),
$x^2 = 1/(p \ln(1/p))$, so $w = 100/p$ and $g \le 2 \cdot 10^4 e^{100}/(n p^3)$. In part (iii),
$x^2 = \delta^2 \sqrt{p n}/\ln(1/p)$, so $w = 100\, \delta^2 \sqrt{p n}$,
$p w \le 100\, c^{3/2}$ and $g \le 2 \cdot 10^4 e^{100 c^{3/2}} \delta^4$; and if $x < 1$,
then the bound of the theorem is below $3/2$, while the formulation complexity is at least
$n \ge 2$. The constants that come out of these estimates are far from optimal.

## Special edge probabilities

Corollary 4.5 lists five special cases of the main theorem, the displays (14) to (18) of the
paper. In each of the following statements, "with probability tending to zero" means: for every
$\eta > 0$ there is $n_0$ such that the probability is at most $\eta$ for all $n \ge n_0$.

```{prf:corollary} $p = n^{-\varepsilon}$ with $\varepsilon < 1/4$
:label: cor-average-case-stable-set-special-dense
:enumerator: 4.5 (14)

Let $\varepsilon < 1/4$ and $p = n^{-\varepsilon}$. Then
$\operatorname{fc}(\mathrm{STAB}(G(n, p))) < (3/2)^{x}$ for
$x = \sqrt{(1 - 4 \varepsilon)\, n^{\varepsilon} \ln n}$ with probability tending to zero.
```

```{prf:corollary} $p = n^{-\varepsilon}$ with $\varepsilon < 1/3$
:label: cor-average-case-stable-set-special-middle
:enumerator: 4.5 (15)

Let $0 < \varepsilon < 1/3$ and $p = n^{-\varepsilon}$. Then
$\operatorname{fc}(\mathrm{STAB}(G(n, p))) < (3/2)^{x}$ for
$x = n^{\varepsilon/2} / \sqrt{\varepsilon \ln n}$ with probability tending to zero.
```

```{prf:corollary} $p = n^{-\varepsilon}$ with $\varepsilon \ge 1/3$
:label: cor-average-case-stable-set-special-sparse
:enumerator: 4.5 (16)

Let $\varepsilon \ge 1/3$ and $p = n^{-\varepsilon}$. Then
$\operatorname{fc}(\mathrm{STAB}(G(n, p))) < (3/2)^{x}$ for
$x = n^{(1 - \varepsilon)/4} / \ln n$ with probability tending to zero.
```

```{prf:corollary} $p = (\ln n)^{6 + \varepsilon} / n$
:label: cor-average-case-stable-set-special-polylog
:enumerator: 4.5 (17)

Let $\varepsilon > 0$ and $p = (\ln n)^{6 + \varepsilon} / n$. Then
$\operatorname{fc}(\mathrm{STAB}(G(n, p))) < (3/2)^{x}$ for
$x = (\ln n)^{1 + \varepsilon/5}$ with probability tending to zero.
```

```{prf:corollary} $p = \delta / \ln n$
:label: cor-average-case-stable-set-special-log
:enumerator: 4.5 (18)

Let $\delta > 0$, $0 < c < \sqrt{2}$ and $p = \delta / \ln n$. Then
$\operatorname{fc}(\mathrm{STAB}(G(n, p))) < n^{c \ln(3/2) / \sqrt{\delta}}$ with probability
tending to zero.
```

For (14), part (i) of the main theorem with $c = 1$ applies: $n p^4 = n^{1 - 4 \varepsilon}$ tends
to infinity and $\ln(n p^4)/p = (1 - 4 \varepsilon)\, n^{\varepsilon} \ln n$. For (15), part (ii)
applies: $n p^3 = n^{1 - 3 \varepsilon}$ tends to infinity and
$p \ln(1/p) = \varepsilon\, n^{-\varepsilon} \ln n$.

For (16) and (17), part (iii) applies with $c = 1$. In (16) take
$\delta = \sqrt{\varepsilon / \ln n}$: then $p^3 n = n^{1 - 3 \varepsilon} \le 1$, the exponent is
$\delta \sqrt{n^{(1 - \varepsilon)/2} / (\varepsilon \ln n)} = n^{(1 - \varepsilon)/4} / \ln n$, and
$C \delta^8 = C (\varepsilon / \ln n)^4$ tends to zero. In (17) take
$\delta = (\ln n)^{-\varepsilon/20}$: then
$p^3 n = (\ln n)^{18 + 3 \varepsilon} / n^2 \le 1$ for large $n$, and since
$\ln(1/p) \le \ln n$ the exponent is at least
$(\ln n)^{-\varepsilon/20} \sqrt{(\ln n)^{3 + \varepsilon/2} / \ln n}
= (\ln n)^{1 + \varepsilon/5}$; and $C \delta^8 = C (\ln n)^{-2 \varepsilon/5}$ tends to zero.

For (18), part (i) applies with a constant $c'$ between $c$ and $\sqrt{2}$. With
$\theta = (c/c')^2 < 1$ we have $n p^4 = n\, \delta^4 / \ln^4 n \ge n^{\theta}$ for large $n$, so
$\ln(n p^4)/p \ge \theta \ln^2 n / \delta$ and
$c' \sqrt{\ln(n p^4)/p} \ge c \ln n / \sqrt{\delta}$; and
$(3/2)^{c \ln n / \sqrt{\delta}} = n^{c \ln(3/2)/\sqrt{\delta}}$.

## The upper bound

```{prf:proposition} The stability number of the random graph
:label: prop-average-case-stable-set-stability-tail
:nonumber:

For every natural number $r$ and every $p \in [0, 1]$,

$$
\mathbb{P}\bigl[ \alpha(G(n, p)) \ge r \bigr] \le \bigl( n\, e^{-p (r - 1)/2} \bigr)^{r} .
$$
```

A set of $r$ vertices is stable with probability
$(1 - p)^{\binom{r}{2}} \le e^{-p r (r - 1)/2}$, and there are $\binom{n}{r} \le n^r$ such sets.

```{prf:proposition} Few stable sets, by the stability number
:label: prop-average-case-stable-set-few-stable-sets-stability
:nonumber:

If a graph $G$ with $n$ vertices has no stable set with more than $r$ vertices, then
$\operatorname{fc}(\mathrm{STAB}(G)) \le (n + 1)^r$.
```

There are $\sum_{i \le r} \binom{n}{i} \le (n + 1)^r$ sets with at most $r$ vertices.

```{prf:proposition} The upper bound, with the exponential
:label: prop-average-case-stable-set-upper-bound-exp
:nonumber:

For every natural number $r$ and every $p \in [0, 1]$,

$$
\mathbb{P}\bigl[ \operatorname{fc}(\mathrm{STAB}(G(n, p))) > (n + 1)^r \bigr]
\le \bigl( n\, e^{-p r/2} \bigr)^{r + 1} .
$$
```

```{prf:theorem} The upper bound for the random graph
:label: thm-average-case-stable-set-upper-bound
:enumerator: 4.6

For every natural number $r \ge 4 \ln n / p$,

$$
\mathbb{P}\bigl[ \operatorname{fc}(\mathrm{STAB}(G(n, p))) > (n + 1)^r \bigr]
\le n^{-(r + 1)} .
$$
```

If the formulation complexity exceeds $(n + 1)^r$, then there is a stable set with $r + 1$
vertices, and $n\, e^{-p r/2} \le 1/n$ for $p r \ge 4 \ln n$. For
$r = \lceil 4 \ln n / p \rceil$ the bound $(n + 1)^r$ is $2^{O(\ln^2 n / p)}$ and the
probability is at most $n^{-4 \ln n / p}$, which is the statement of the paper.

## The uniform model

In the uniform model there is one linear program for a whole family of graphs. The feasible
solutions are all subsets of a ground set $V$ with $n$ elements, and the graphs enter through
the objective functions.

```{prf:definition} Graphs with vertices in $V$
:label: def-average-case-stable-set-vertex-graph
:nonumber:

A *graph with vertices in $V$* is a pair of a set $a \subseteq V$ and a graph $G$ with vertex
set $V(G) = a$.
```

```{prf:definition} The objective functions of the uniform model
:label: def-average-case-stable-set-uniform-objective
:enumerator: 2.8

Let $\mathcal{G}$ be a family of graphs with vertices in $V$. *Objective functions of the
uniform model* for $\mathcal{G}$ are functions $f_G$ on the subsets of $V$, one for every
$G \in \mathcal{G}$, with

1. $\max_{S \subseteq V} f_G(S) = \alpha(G)$, and
2. $f_G(S) = |V(G) \cap S|$ whenever $|V(G) \cap S| \le 1$.
```

```{prf:definition} The formulation complexity in the uniform model
:label: def-average-case-stable-set-fc-uniform
:nonumber:

For a family $\mathcal{G}$, objective functions $f$ and a relative error $\rho \ge 0$, the
formulation complexity $\operatorname{fc}(\mathcal{G}, f, \rho)$ is the formulation complexity
of the maximization problem with the feasible solutions $S \subseteq V$, the instances
$G \in \mathcal{G}$, the objective functions $f_G$ and the guarantee
$f_G^* = (1 + \rho)\, \alpha(G)$.
```

The class $\mathrm{STAB}^u(\mathcal{G}, \rho)$ of the paper consists of these problems for all
objective functions of the uniform model, and its formulation complexity is the least
$\operatorname{fc}(\mathcal{G}, f, \rho)$. The statements below are for every $f$.

```{prf:definition} The edge deletion objective
:label: def-average-case-stable-set-edge-deletion-objective
:nonumber:

For a graph $G$ with vertices in $V$ and $S \subseteq V$ let
$f_G(S) = |V(G) \cap S| - |E(G[S])|$, the number of vertices of $G$ in $S$ minus the number of
edges of $G$ with both ends in $S$.
```

```{prf:proposition} The edge deletion objective is admissible
:label: prop-average-case-stable-set-edge-deletion
:nonumber:

For every family $\mathcal{G}$ the functions $f_G(S) = |V(G) \cap S| - |E(G[S])|$ are objective
functions of the uniform model.
```

This is the example after Definition 2.8, whose first condition the paper leaves to the reader.
A set $T$ of vertices that is not stable contains an edge; deleting one of its ends removes one
vertex and at least one edge inside $T$. By induction $|T| \le \alpha(G) + |E(G[T])|$.

```{prf:lemma} The stability number of the uniformly random graph
:label: lem-average-case-stable-set-stability-half
:enumerator: 3.2

Let $n \ge 4$ and let $r$ be a natural number with $n^3 \le 2^r$. Then
$\mathbb{P}[\alpha(G(n, 1/2)) \ge r] \le 1/n$.
```

The probability is at most $\binom{n}{r}\, 2^{-\binom{r}{2}}$, and
$n^{r + 1} \le 2^{\binom{r}{2}}$ follows from $n^3 \le 2^r$ and $r \ge 6$. The condition on
$r$ is $r \ge 3 \log_2 n$.

```{prf:proposition} Families with good graphs on many vertex sets
:label: prop-average-case-stable-set-uniform-lower-bound
:nonumber:

Let $\mathcal{G}$ be a family of graphs with vertices in $V$, let $F \subseteq V$ and let
$s \ge 1$ be a natural number. Suppose that for every set $a$ with $F \subseteq a \subseteq V$
the family contains a graph $G$ with $V(G) = a$ and $\alpha(G) \le s$. Then for all objective
functions $f$ of the uniform model and all $\rho \ge 0$,

$$
\operatorname{fc}(\mathcal{G}, f, \rho) \ge 2^{(n - |F|)/(8 (1 + \rho) s)} - 1 .
$$
```

For $a' \subseteq V \setminus F$ let $G_{a'} \in \mathcal{G}$ be a graph with vertex set
$F \cup a'$ and $\alpha(G_{a'}) \le s$. For $b \subseteq V \setminus F$ with
$|a' \cap b| \le 1$ the second condition on the objective functions gives the slack
$(1 + \rho)\, \alpha(G_{a'}) - |a' \cap b|$ at the solution $b$. Adding the nonnegative number
$(1 + \rho) (s - \alpha(G_{a'}))$ to the row of $G_{a'}$ gives a nonnegative matrix with rows and
columns indexed by the subsets of $V \setminus F$, whose entries are $(1 + \rho) s$ on disjoint
pairs and $(1 + \rho) s - 1$ on pairs with one common element. By the
[bound for shifts of unique disjointness](../common-information-unique-disjointness/index.md#thm-common-information-unique-disjointness-nonneg-rank)
its nonnegative rank is at least $2^{(n - |F|)/(8 (1 + \rho) s)}$. Shifts of rows do not increase
the LP rank, and the nonnegative rank is at most the LP rank plus one.

```{prf:theorem} The uniform model for a random family
:label: thm-average-case-stable-set-uniform-model-exact
:enumerator: 3.1

Let $n \ge 6$ and $k = \lceil n/4 \rceil$, let $s$ be a natural number with $4 n^2 \le 2^s$,
and let $p \in [0, 1]$ with $p \ge 2^{n - \binom{k}{2}}$. Let $\mathcal{G}$ be the random family
that contains every graph with vertices in $[n]$ with probability $p$, independently. Then with
probability at least $1 - 2^{-2^n}$,

$$
\operatorname{fc}(\mathcal{G}, f, 0) \ge 2^{(n - k)/(8 s)} - 1
$$

for all objective functions $f$ of the uniform model.
```

```{prf:corollary} The uniform model for a random family, with relative error
:label: cor-average-case-stable-set-uniform-model
:enumerator: 3.3

In the situation of the theorem let $\rho \ge 0$. Then with probability at least
$1 - 2^{-2^n}$,

$$
\operatorname{fc}(\mathcal{G}, f, \rho) \ge 2^{(n - k)/(8 (1 + \rho) s)} - 1
$$

for all objective functions $f$ of the uniform model.
```

With $s = \lceil \log_2(4 n^2) \rceil \le 2 \log_2 n + 3$ the bound of the theorem is
$2^{\Omega(n / \log n)}$, and for $\rho \le n^{1 - \varepsilon} / \log n$ the bound of the
corollary is $2^{\Omega(n^{\varepsilon})}$.

For the proof, call a graph with vertex set $a$ *good* if its stability number is at most $s$.
At most $\binom{j}{s + 1}\, 2^{\binom{j}{2} - \binom{s + 1}{2}}$ of the $2^{\binom{j}{2}}$ graphs
on a set $a$ with $j$ elements are not good, and $10\, n^{s + 1} \le 2^{\binom{s + 1}{2}}$ follows
from $4 n^2 \le 2^s$; so at least nine tenths of them are good. The family avoids a given set
of $m$ graphs with probability $(1 - p)^m \le e^{-p m}$. Hence for $j \ge k$ the family
contains no good graph on $a$ with probability at most
$\exp(-\tfrac{9}{10}\, p\, 2^{\binom{k}{2}}) \le \exp(-\tfrac{9}{10}\, 2^n)$. Fix a set $F$ with
$k$ elements. There are at most $2^n$ sets $a \supseteq F$, and
$2^n \exp(-\tfrac{9}{10}\, 2^n) \le 2^{-2^n}$ for $n \ge 6$. So with probability at least
$1 - 2^{-2^n}$ the family contains a good graph on every set that contains $F$, and the
proposition applies.

:::{admonition} Stronger than the paper
:class: tip

- **Main Theorem 3.1 and Corollary 3.3.** The statements hold for $n \ge 6$, where the paper
  has $n \ge 40$, with the explicit bound $2^{(n - \lceil n/4 \rceil)/(8 (1 + \rho) s)} - 1$ for
  every $\rho \ge 0$ and every natural number $s$ with $4 n^2 \le 2^s$
  ([](#thm-average-case-stable-set-uniform-model-exact),
  [](#cor-average-case-stable-set-uniform-model)). The paper has $2^{\Omega(n / \log n)}$ and,
  for $\rho \le n^{1 - \varepsilon} / \log n$, $2^{\Omega(n^{\varepsilon})}$.
- **Lemma 3.2.** The lemma holds for $n \ge 4$ ([](#lem-average-case-stable-set-stability-half));
  the paper has $n \ge 10$.
- **Lemma 4.3.** The lemma holds for all $0 \lt p \lt 1$
  ([](#lem-average-case-stable-set-second-moment)); the paper assumes $p \le 1/2$.
- **Main Theorem 4.4.** In part (i) the constant in front of the square root is any
  $c \lt \sqrt{2}$ ([](#thm-average-case-stable-set-random-dense)); the paper has
  $c \lt 2/\sqrt{3}$. Part (iii) does not need $p \gt 1/n$
  ([](#thm-average-case-stable-set-random-sparse)).
- **Theorem 4.6.** The theorem holds for all $p$, with explicit constants
  ([](#thm-average-case-stable-set-upper-bound)); the paper assumes $p \le 1/2$.
:::

:::{note}
**Differences from the paper.** The stable set problem is the independent set problem of the
core for the factor one; its instances are sets of vertices, which stand for the induced
subgraphs. An induced subgraph isomorphic to the gadget is an embedding of graphs, an injective
map that preserves adjacency and non-adjacency. The lemma needs no finiteness of $G$. The bound
is stated as: every natural number below $(3/2)^t - 2$ is below the formulation complexity. The
paper passes through the nonnegative rank of the matrix of unique disjointness with one row
removed; here the counting argument of Kaibel and Weltge is applied directly to an LP
factorization of the slack matrix, which gives the same bound. Statements with stability numbers
are proved in doubled form, with $t (t - 1)$ in place of $\binom{t}{2}$.

In Lemma 4.3 the random graph is the measure of Mathlib on the graphs with an arbitrary finite
vertex set, and $p$ is an element of the unit interval. The hypothesis $p \le 1/2$ of the paper
is not needed: the proof bounds the number of non-edges of $H$ inside the common part of two
copies by $\binom{k}{2}$ instead of trading edges against non-edges. It counts injective maps
instead of subgraphs isomorphic to $H$, so the automorphism group of $H$ does not occur, and it
sums over the subsets of the common part instead of counting the copies with a common part of a
given size, which gives the denominator $n$ in place of $n - v$. The constant $c_0$ is given by
the equation $w e^{w} = 1/\sqrt{2}$ and not through the Lambert function, which is not in
Mathlib.

Lemma 4.1 is stated for the subdivision of the complete graph, which contains the subdivisions
of all graphs with $t$ vertices as induced subgraphs, and it is proved by distributing weights
and not as in the paper. Theorem 4.6 is stated with explicit constants, for every natural
number $r \ge 4 \ln n / p$ in place of the asymptotic notation, and for all $p$, without the
hypothesis $p \le 1/2$.

Main Theorem 4.4 is stated with explicit quantifiers in place of the asymptotic notation, and
the events are failures, with a bound on their probability. Part (i) says that the probability
of failure tends to zero as $n p^4 \to \infty$, uniformly in $p$. Here the constant $c$
multiplies the square root, as in the proof of the paper, and the range is $c < \sqrt{2}$: it
contains the range $c < 2/\sqrt{3}$ of the paper, and also the statement (11) as printed, with
$c$ under the square root, since $\sqrt{c} < \sqrt{2}$. The larger range comes from the number
of vertices of the gadget, see the errata. Part (ii) holds for all $p$ below an absolute
constant, with the probability of failure at most $C/(n p^3)^2$, which is $O(1/c^6)$ for
$p \ge c/\sqrt[3]{n}$. In part (iii) the condition $p \le c/\sqrt[3]{n}$ is written as
$p^3 n \le c^3$, the constant depends on $c$ only, and the condition $p > 1/n$ of the paper is
not needed. The paper chooses $\ell$ so as to minimize the bound up to lower order terms; here
$\ell = 2 \lceil \ln(1/p)/2 \rceil$, which changes the constants only.

The five displays of Corollary 4.5 are separate statements. The edge probability is an element
$p$ of the unit interval with the given value, and the vertex set is any finite set with $n$
elements. Display (14) does not need $\varepsilon > 0$, display (16) does not need
$\varepsilon < 1$, and in (17) the number $\varepsilon$ is any positive number. For (18) see the
errata.

In the uniform model a family is a set of pairs of a set $a \subseteq V$ and a graph on $a$,
and the random family is the measure `ProbabilityTheory.setBernoulli Set.univ p` of Mathlib on
the sets of such pairs. The stability number is `SimpleGraph.indepNum`. The statements hold for
all objective functions that satisfy the two conditions of Definition 2.8, which is the minimum
over the class of problems of the paper. The proof of Main Theorem 3.1 is not that of the
paper. The paper shows that with probability at least $1 - 2^{-2^n}$ at most a fraction
$1/(24 \log n)$ of the sets with $\lceil n/4 \rceil$ elements have no good graph in the family,
and then applies Theorem 2.13, the robustness of the bound for unique disjointness when rows
are deleted. The estimate (9) of the paper gives more: by the union bound, with the same
probability no set with at least $\lceil n/4 \rceil$ elements is without a good graph. Then
the graphs on the sets $F \cup a'$, for a fixed set $F$ with $\lceil n/4 \rceil$ elements, give
a complete shifted matrix of unique disjointness on the $n - \lceil n/4 \rceil$ remaining
elements, and the bound for shifts of unique disjointness applies without any deleted row. So
Theorem 2.13 is not needed. It is Corollary 5.10 of the paper on common information and unique
disjointness, and it is formalized in the entry on that paper, in a stronger form
([](../common-information-unique-disjointness/index.md#cor-common-information-unique-disjointness-removal-fixed-size)).
In the bound, a natural number $s$ with
$4 n^2 \le 2^s$ replaces $3 \log n$; the hypothesis $n \ge 40$ becomes $n \ge 6$, the
hypothesis on $p$ follows from that of the paper, and the hypothesis $n \ge 10$ of Lemma 3.2
becomes $n \ge 4$. Corollary 3.3 is stated for every $\rho \ge 0$ with an explicit bound.
:::

## Coverage

This entry covers the results of Sections 3 and 4 of the paper. Section 3: Main Theorem 3.1,
Lemma 3.2 and Corollary 3.3, with Definition 2.8 and the example after it. Section 4: Lemma 4.1
for the complete graph, Lemma 4.2, equation (10) for the complete graph, Lemma 4.3, Main
Theorem 4.4, Corollary 4.5 and Theorem 4.6. The framework of Section 2 (Definitions 2.1, 2.3
and 2.6, Lemma 2.5, Theorem 2.7 and Theorem 2.12) is in the core. Theorem 2.13, a result
quoted from the paper on common information, is not used by the proofs here; it is part of the
entry [Common information and unique disjointness](../common-information-unique-disjointness/index.md).
Example 2.14, the family of all complete graphs, is the case $F = \emptyset$, $s = 1$ of the
proposition on families with good graphs, which gives the bound $2^{n/8} - 1$ for it; the
example itself, with the unshifted matrix of unique disjointness, is not a separate statement.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/AverageCaseSTAB/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/average-case-stable-set.md
```
