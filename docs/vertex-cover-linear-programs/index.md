---
title: "No small linear program approximates vertex cover within a factor 2 − ε [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/vertex-cover-linear-programs.md
```

:::{note}
This entry formalizes results of the paper *No small linear program approximates vertex cover
within a factor $2 - \epsilon$* by Abbas Bazzi, Samuel Fiorini, Sebastian Pokutta and Ola
Svensson [@bazzi2019small]: the reduction theorem for linear programming relaxations
(Theorem 4.4), the reductions from the one-free-bit constraint satisfaction problem to vertex
cover and to independent set on the host graph, which prove Main Theorem 4.10 from the hardness
of the constraint satisfaction problem (Theorem 4.8), the analogous reduction for vertex cover
in hypergraphs (Main Theorem 6.16), and the linear program of linear size for independent set
(Theorem 5.3). Numbers refer to the arXiv version.
:::

The standard linear programming relaxation of vertex cover, with a variable for every vertex and
a constraint for every edge, approximates the minimum cost of a vertex cover within a factor
$2$. The paper shows that no linear program of polynomial size does better, whatever its
variables and constraints are: for infinitely many $n$ there is a graph on $n$ vertices such
that every linear program of size $n^{o(\log n / \log \log n)}$ for vertex cover on this graph
has integrality gap $2 - o(1)$, and for independent set no such linear program achieves a
constant factor.

The proof has two steps. The first shows that the one-free-bit constraint satisfaction problem,
whose predicates have exactly two accepting configurations, cannot be approximated by small
linear programs. It combines the Sherali–Adams integrality gaps for unique games of Charikar,
Makarychev and Makarychev [@charikar2009integrality], the one-free-bit test of Bansal and Khot
[@bansal2009optimal], and the theorem of Chan, Lee, Raghavendra and Steurer that Sherali–Adams
relaxations are optimal among linear programs for constraint satisfaction problems
[@chan2016approximate]. This step is not formalized here. The second step is a reduction
from the constraint satisfaction problem to vertex cover and to independent set on one graph, in
the framework of Braun, Pokutta and Zink [@braun2014affine]. This entry formalizes the second
step on top of the entry
[Extended formulations: the core](../extended-formulations-core/index.md), where formulation
complexity and reductions between optimization problems are defined, together with the
corresponding reduction for hypergraphs and the upper bound of the paper for independent set.

## Linear programming relaxations

An optimization problem consists of a set of feasible solutions and a set of instances, each of
which assigns a value or a cost to every feasible solution (Definition 4.1). A linear
programming relaxation is a system of linear inequalities together with a point for every
feasible solution and an affine function for every instance that takes the values of the
instance at these points (Definition 4.2). Its size is the number of inequalities, and it
achieves

- the approximation factor $\rho \ge 1$ for a minimization problem if
  $\mathrm{OPT}(\mathcal{I}) \le \rho\, \mathrm{LP}(\mathcal{I})$ for all instances,
- the approximation factor $\rho \ge 1$ for a maximization problem if
  $\mathrm{LP}(\mathcal{I}) \le \rho\, \mathrm{OPT}(\mathcal{I})$ for all instances, and
- completeness $c$ and soundness $s$ for a maximization problem if
  $\mathrm{LP}(\mathcal{I}) \le c$ for all instances with $\mathrm{OPT}(\mathcal{I}) \le s$,

where $\mathrm{LP}(\mathcal{I})$ is the optimum of the affine function of the instance over the
solutions of the system. The least size of such a relaxation is the formulation complexity
$\operatorname{fc}_+(\Pi, \rho)$ or $\operatorname{fc}_+(\Pi, c, s)$. In the
[core](../extended-formulations-core/index.md#def-extended-formulations-core-fc-lp) these are
formulation complexities with a completeness guarantee, the bound required of the linear
program, and a soundness guarantee, which selects the instances for which it is required.

```{prf:theorem} Reduction to a minimization problem
:label: thm-vertex-cover-linear-programs-reduction
:enumerator: 4.4

Let $\Pi_1$ be a maximization problem and $\Pi_2$ a minimization problem, and let every instance
$\mathcal{I}_1$ and every solution $S_1$ of $\Pi_1$ be mapped to an instance $\mathcal{I}_2$ and
a solution $S_2$ of $\Pi_2$ with

$$
\operatorname{Val}_{\mathcal{I}_1}(S_1)
  = \mu - \zeta_{\mathcal{I}_1} \operatorname{Cost}_{\mathcal{I}_2}(S_2),
\qquad
\mathrm{OPT}(\mathcal{I}_1) = \mu - \zeta_{\mathcal{I}_1} \mathrm{OPT}(\mathcal{I}_2),
$$

where $\zeta_{\mathcal{I}_1} \ge 0$ and $\mu$ does not depend on the instance. Then for
$c, s < \mu$

$$
\operatorname{fc}_+(\Pi_1, c, s)
  \le \operatorname{fc}_+ \Bigl( \Pi_2, \frac{\mu - s}{\mu - c} \Bigr) .
$$
```

The same system of inequalities serves both problems: the point of $S_1$ is the point of $S_2$,
and the affine function of $\mathcal{I}_1$ is $\mu - \zeta_{\mathcal{I}_1}$ times the one of
$\mathcal{I}_2$. In the formalization the theorem is the
[reduction to a minimization problem](../extended-formulations-core/index.md#thm-extended-formulations-core-reduction-to-min)
of the core, and the second identity is needed only as the inequality
$\zeta_{\mathcal{I}_1} \mathrm{OPT}(\mathcal{I}_2) \ge \mu - s$ for the instances
$\mathcal{I}_1$ with optimum at most $s$.

```{prf:theorem} Reduction to a maximization problem
:label: thm-vertex-cover-linear-programs-reduction-max
:nonumber:

Let $\Pi_1$ and $\Pi_2$ be maximization problems, and let every instance and every solution of
$\Pi_1$ be mapped to an instance and a solution of $\Pi_2$ with

$$
\operatorname{Val}_{\mathcal{I}_1}(S_1)
  = \zeta_{\mathcal{I}_1} \operatorname{Val}_{\mathcal{I}_2}(S_2) - \mu,
\qquad
\mathrm{OPT}(\mathcal{I}_1) = \zeta_{\mathcal{I}_1} \mathrm{OPT}(\mathcal{I}_2) - \mu,
$$

where $\zeta_{\mathcal{I}_1} \ge 0$. Then for $\mu + c \ge 0$ and $\mu + s > 0$

$$
\operatorname{fc}_+(\Pi_1, c, s)
  \le \operatorname{fc}_+ \Bigl( \Pi_2, \frac{\mu + c}{\mu + s} \Bigr) .
$$
```

This is the form for reductions between maximization problems that the paper mentions after
Theorem 4.4; it is the
[reduction to a maximization problem](../extended-formulations-core/index.md#thm-extended-formulations-core-reduction-to-max)
of the core.

## Vertex cover and independent set

Vertex covers and independent sets, the two problems on a fixed graph and their formulation
complexities are used by other entries too; their definitions are in the entry
[Extended formulations: the core](../extended-formulations-core/index.md), and they are stated
here again under the numbers of the paper.

```{prf:definition} Vertex covers
:label: def-vertex-cover-linear-programs-vertex-cover
:nonumber:

A vertex cover of a graph $G$ is a set of vertices that contains an endpoint of every edge.
```

```{prf:definition} Independent sets
:label: def-vertex-cover-linear-programs-independent-set
:nonumber:

An independent set of a graph $G$ is a set of vertices that contains no edge.
```

Both problems are considered on a fixed graph $G = (V, E)$, with one instance for every induced
subgraph $H$, which is given by its set $W = V(H)$ of vertices.

```{prf:definition} The optimum of a vertex cover instance
:label: def-vertex-cover-linear-programs-vertex-cover-opt
:enumerator: 4.5

For a set $W$ of vertices, the cost of a vertex cover $U$ of $G$ is $|U \cap W|$, and
$\mathrm{OPT}(W)$ is the infimum of the costs of the vertex covers of $G$.
```

```{prf:definition} The vertex cover problem
:label: def-vertex-cover-linear-programs-fc-vertex-cover
:enumerator: 4.5

The problem $\mathrm{VertexCover}(G)$ has the vertex covers of $G$ as feasible solutions and an
instance for every set $W$ of vertices, with the cost $|U \cap W|$. Its formulation complexity
$\operatorname{fc}_+(\mathrm{VertexCover}(G), \rho)$ is the least size of a linear programming
relaxation with $\mathrm{LP}(W) \ge \mathrm{OPT}(W) / \rho$ for all $W$.
```

```{prf:definition} The optimum of an independent set instance
:label: def-vertex-cover-linear-programs-independent-set-opt
:enumerator: 4.6

For a set $W$ of vertices, the value of an independent set $I$ of $G$ is $|I \cap W|$, and
$\mathrm{OPT}(W)$ is the supremum of the values of the independent sets of $G$.
```

```{prf:definition} The independent set problem
:label: def-vertex-cover-linear-programs-fc-independent-set
:enumerator: 4.6

The problem $\mathrm{IndependentSet}(G)$ has the independent sets of $G$ as feasible solutions
and an instance for every set $W$ of vertices, with the value $|I \cap W|$. Its formulation
complexity $\operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho)$ is the least size of a linear
programming relaxation with $\mathrm{LP}(W) \le \rho\, \mathrm{OPT}(W)$ for all $W$.
```

The instances have costs $0$ and $1$ on the vertices, which makes the lower bounds stronger. A
vertex cover of $G$ meets $W$ in a vertex cover of the induced subgraph, and every vertex cover
of the induced subgraph extends to one of $G$, so $\mathrm{OPT}(W)$ is the vertex cover number
of the induced subgraph; similarly for independent sets.

```{prf:proposition} The optima are attained
:label: prop-vertex-cover-linear-programs-optimum
:nonumber:

Let $G$ be a graph on finitely many vertices and $W$ a set of vertices. Then some vertex cover
$U$ has $|U \cap W|$ equal to the optimum of the vertex cover instance, and no vertex cover has
less; and some independent set $I$ has $|I \cap W|$ equal to the optimum of the independent set
instance, and no independent set has more.
```

```{prf:proposition} Larger factors are easier
:label: prop-vertex-cover-linear-programs-monotone
:nonumber:

Let $G$ be a graph on finitely many vertices and $\rho \le \rho'$. Then
$\operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho')
  \le \operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho)$,
and if $\rho > 0$ also
$\operatorname{fc}_+(\mathrm{VertexCover}(G), \rho')
  \le \operatorname{fc}_+(\mathrm{VertexCover}(G), \rho)$.
```

## One-free-bit constraint satisfaction problems

```{prf:definition} One-free-bit predicates
:label: def-vertex-cover-linear-programs-one-free-bit
:enumerator: 2.1

A one-free-bit predicate of arity $k$ on the Boolean variables $x_1, \dots, x_n$ consists of a
set $S$ of $k$ variables and two different assignments
$\alpha_1, \alpha_2 \in \{0, 1\}^S$, its accepting configurations.
```

```{prf:definition} Satisfied predicates
:label: def-vertex-cover-linear-programs-satisfies
:enumerator: 2.1

An assignment $x \in \{0, 1\}^n$ satisfies the predicate if its restriction to $S$ is
$\alpha_1$ or $\alpha_2$.
```

```{prf:definition} The value of an assignment
:label: def-vertex-cover-linear-programs-csp-value
:enumerator: 4.7

For a set $\mathcal{P}$ of predicates and an assignment $x$, the value
$\operatorname{Val}_{\mathcal{P}}(x)$ is the fraction of the predicates of $\mathcal{P}$ that
$x$ satisfies.
```

```{prf:definition} The one-free-bit constraint satisfaction problem
:label: def-vertex-cover-linear-programs-fc-one-free-bit
:enumerator: 4.7

The problem $\text{1F-CSP}(n, k)$ has the assignments $x \in \{0, 1\}^n$ as feasible solutions
and an instance for every nonempty set $\mathcal{P}$ of one-free-bit predicates of arity $k$,
with the value $\operatorname{Val}_{\mathcal{P}}(x)$. Its formulation complexity
$\operatorname{fc}_+(\text{1F-CSP}(n, k), c, s)$ is the least size of a linear programming
relaxation with $\mathrm{LP}(\mathcal{P}) \le c$ for all $\mathcal{P}$ with
$\mathrm{OPT}(\mathcal{P}) \le s$.
```

Theorem 4.8 of the paper states that for every $\varepsilon > 0$ there is an arity $k$ with
$\operatorname{fc}_+(\text{1F-CSP}(n, k), 1 - \varepsilon, \varepsilon)
  \ge n^{\Omega(\log n / \log \log n)}$
for infinitely many $n$. It is the result of the first step of the proof and is not part of
this entry.

## The host graph

The host graph is a universal version of the graph of Feige, Goldwasser, Lovász, Safra and
Szegedy [@feige1996interactive]: it encodes all predicates at once.

```{prf:definition} The vertices of the host graph
:label: def-vertex-cover-linear-programs-host-vertex
:enumerator: 4.9

The vertices of the host graph $G^*(n, k)$ are the pairs $(P, \alpha)$ of a one-free-bit
predicate $P$ of arity $k$ on $n$ variables and one of its two accepting configurations
$\alpha$.
```

```{prf:definition} The host graph
:label: def-vertex-cover-linear-programs-host-graph
:enumerator: 4.9

Two vertices $(P_1, \alpha_1)$ and $(P_2, \alpha_2)$ of $G^*(n, k)$ are adjacent if the
configurations are incompatible: $\alpha_1(i) \ne \alpha_2(i)$ for a common variable $x_i$ of
the two predicates.
```

```{prf:proposition} The size of the host graph
:label: prop-vertex-cover-linear-programs-host-card
:nonumber:

The host graph $G^*(n, k)$ has $2 \binom{n}{k} \binom{2^k}{2}$ vertices.
```

For a fixed arity this is a polynomial in $n$. For an assignment $x$ let $I(x)$ be the set of
the vertices $(P, \alpha)$ such that $x$ extends $\alpha$, and $U(x)$ its complement. Two
configurations that $x$ extends are compatible, so $I(x)$ is an independent set and $U(x)$ is a
vertex cover. Conversely, the configurations in an independent set $I$ are pairwise compatible,
so some assignment $x$ extends all of them: $I \subseteq I(x)$, and the complementary vertex
cover contains $U(x)$. Hence the vertex covers $U(x)$ and the independent sets $I(x)$ attain the
optima of all instances.

For a set $\mathcal{P}$ of $m$ predicates let $W(\mathcal{P})$ be the set of the $2m$ vertices
$(P, \alpha)$ with $P \in \mathcal{P}$. If $x$ satisfies $P$, it extends exactly one of the two
accepting configurations, and otherwise none. Therefore

$$
\operatorname{Val}_{\mathcal{P}}(x)
  = \frac{1}{m}\, |I(x) \cap W(\mathcal{P})|
  = 2 - \frac{1}{m}\, |U(x) \cap W(\mathcal{P})| .
$$

## From constraint satisfaction to vertex cover and independent set

```{prf:theorem} From constraint satisfaction to vertex cover
:label: thm-vertex-cover-linear-programs-vertex-cover
:enumerator: 4.10

For all $n$ and $k$ and all $c, s < 2$,

$$
\operatorname{fc}_+(\text{1F-CSP}(n, k), c, s)
  \le \operatorname{fc}_+ \Bigl( \mathrm{VertexCover}(G^*(n, k)), \frac{2 - s}{2 - c} \Bigr) .
$$
```

This is the reduction to a minimization problem with the maps
$\mathcal{P} \mapsto W(\mathcal{P})$ and $x \mapsto U(x)$, the shift $\mu = 2$ and the factor
$\zeta_{\mathcal{P}} = 1/m$.

```{prf:theorem} From constraint satisfaction to independent set
:label: thm-vertex-cover-linear-programs-independent-set
:enumerator: 4.10

For all $n$ and $k$ and all $c \ge 0$ and $s > 0$,

$$
\operatorname{fc}_+(\text{1F-CSP}(n, k), c, s)
  \le \operatorname{fc}_+ \Bigl( \mathrm{IndependentSet}(G^*(n, k)), \frac{c}{s} \Bigr) .
$$
```

This is the reduction to a maximization problem with the maps
$\mathcal{P} \mapsto W(\mathcal{P})$ and $x \mapsto I(x)$ and the shift $\mu = 0$.

```{prf:corollary} Hardness from the hardness of constraint satisfaction
:label: cor-vertex-cover-linear-programs-hardness
:enumerator: 4.10

For all $n$ and $k$ and $0 \le \varepsilon < 2/3$,

$$
\operatorname{fc}_+ \bigl( \mathrm{VertexCover}(G^*(n, k)), 2 - 3 \varepsilon \bigr)
  \ge \operatorname{fc}_+(\text{1F-CSP}(n, k), 1 - \varepsilon, \varepsilon),
$$

and for $0 < \varepsilon \le 1/2$,

$$
\operatorname{fc}_+ \bigl( \mathrm{IndependentSet}(G^*(n, k)), 1/(2 \varepsilon) \bigr)
  \ge \operatorname{fc}_+(\text{1F-CSP}(n, k), 1 - \varepsilon, \varepsilon) .
$$
```

For $c = 1 - \varepsilon$ and $s = \varepsilon$ the factors of the two theorems are
$(2 - \varepsilon)/(1 + \varepsilon) \ge 2 - 3 \varepsilon$ and
$(1 - \varepsilon)/\varepsilon \ge 1/(2 \varepsilon)$. Together with Theorem 4.8 and the size of
the host graph, the corollary gives Main Theorem 4.10 of the paper: for every $\varepsilon > 0$
and infinitely many $N$ there is a graph $G$ on $N$ vertices with
$\operatorname{fc}_+(\mathrm{VertexCover}(G), 2 - \varepsilon)$ and
$\operatorname{fc}_+(\mathrm{IndependentSet}(G), 1/\varepsilon)$ at least
$N^{\Omega(\log N / \log \log N)}$.

## A small linear program for independent set

The lower bound for independent set cannot be improved to a factor that grows like a power of
$n$ with exponent above one half: there is a small linear program with approximation factor
$2 \sqrt{n}$. It comes from a greedy colouring. Let $I_1$ be an independent set of maximum size,
$I_2$ an independent set of maximum size among the remaining vertices, and so on, until all
vertices are covered.

```{prf:lemma} Independent sets and greedy colourings
:label: lem-vertex-cover-linear-programs-greedy
:enumerator: 5.1

Every graph on $n$ vertices has a proper colouring such that every independent set meets $p$
colour classes with $p^2 \le 2n$. In particular $p \le \lfloor 2 \sqrt{n} \rfloor$.
```

This is an observation of Feige and Jozeph. Let the independent set $I$ meet the classes
$I_{j_1}, \dots, I_{j_p}$ of a greedy colouring, with $j_1 < \dots < j_p$. When $I_{j_i}$ was
chosen, the vertices of $I$ in the classes $I_{j_i}, \dots, I_{j_p}$ were still present and
formed an independent set of at least $p - i + 1$ vertices, so $|I_{j_i}| \ge p - i + 1$.
Summing over $i$ gives $n \ge p (p + 1)/2$.

The linear program has a variable $x_v$ for every vertex and a variable $y_j$ for every colour
class, and the constraints

$$
0 \le x_v \le y_j \le 1 \quad \text{for } v \in I_j,
\qquad
\sum_j y_j \le 2 \sqrt{n} .
$$

An independent set $I$ is represented by the indicator of its vertices and of the colour classes
it meets, which is feasible by the lemma, and the instance of a set $W$ of vertices has the
objective function $\sum_{v \in W} x_v$. On the feasible region
$\sum_{v \in W} x_v \le \sum_j |I_j \cap W|\, y_j \le 2 \sqrt{n}\, \mathrm{OPT}(W)$, because
every $I_j$ is an independent set (Lemma 5.2).

```{prf:theorem} A linear program of linear size for independent set
:label: thm-vertex-cover-linear-programs-upper
:enumerator: 5.3

For every graph $G$ on $n$ vertices,

$$
\operatorname{fc}_+ \bigl( \mathrm{IndependentSet}(G), 2 \sqrt{n} \bigr) \le 3n + 1 .
$$
```

The linear program depends on the graph and is hard to construct, which the model allows.

## Vertex cover in hypergraphs

The reduction to vertex cover has an analogue for hypergraphs whose hyperedges have $q$
vertices, with a constraint satisfaction problem over an alphabet of $q$ letters in place of the
one-free-bit problem.

```{prf:definition} Vertex covers of hypergraphs
:label: def-vertex-cover-linear-programs-hyper-vertex-cover
:nonumber:

A vertex cover of a hypergraph is a set of vertices that meets every hyperedge.
```

```{prf:definition} The optimum of a vertex cover instance in a hypergraph
:label: def-vertex-cover-linear-programs-hyper-opt
:enumerator: 6.12

For a set $W$ of vertices of a hypergraph, $\mathrm{OPT}(W)$ is the infimum of $|U \cap W|$ over
the vertex covers $U$ of the hypergraph.
```

```{prf:definition} The vertex cover problem of a hypergraph
:label: def-vertex-cover-linear-programs-fc-hyper-vertex-cover
:enumerator: 6.12

The vertex cover problem of a hypergraph $H$ has the vertex covers of $H$ as feasible solutions
and an instance for every set $W$ of vertices, with the cost $|U \cap W|$. Its formulation
complexity $\operatorname{fc}_+(\mathrm{VertexCover}(H), \rho)$ is the least size of a linear
programming relaxation with $\mathrm{LP}(W) \ge \mathrm{OPT}(W)/\rho$ for all $W$.
```

```{prf:definition} Not-equal predicates
:label: def-vertex-cover-linear-programs-not-equal
:enumerator: 6.1

A not-equal predicate of arity $k$ on variables $x_1, \dots, x_n$ with values in
$\mathbb{Z}_q$ consists of a set $S$ of $k$ variables and a value $a_i \in \mathbb{Z}_q$ for
every $i \in S$.
```

```{prf:definition} Satisfied not-equal predicates
:label: def-vertex-cover-linear-programs-satisfies-ne
:enumerator: 6.1

An assignment $x \in \mathbb{Z}_q^n$ satisfies the not-equal predicate if $x_i \ne a_i$ for all
$i \in S$.
```

```{prf:definition} The value of an assignment for not-equal predicates
:label: def-vertex-cover-linear-programs-ne-value
:enumerator: 6.13

For a set of not-equal predicates and an assignment $x$, the value is the fraction of the
predicates that $x$ satisfies.
```

```{prf:definition} The not-equal constraint satisfaction problem
:label: def-vertex-cover-linear-programs-fc-not-equal
:enumerator: 6.13

The problem $\text{Not-Equal-CSP}(n, q, k)$ has the assignments $x \in \mathbb{Z}_q^n$ as
feasible solutions and an instance for every nonempty set of not-equal predicates of arity $k$,
with the fraction of satisfied predicates as value. Its formulation complexity with completeness
$c$ and soundness $s$ is the least size of a linear programming relaxation whose value is at
most $c$ for all instances with optimum at most $s$.
```

```{prf:definition} The host hypergraph
:label: def-vertex-cover-linear-programs-host-hypergraph
:enumerator: 6.15

The vertices of the host hypergraph $H^*(n, q, k)$ are the not-equal predicates of arity $k$ on
$n$ variables with values in $\mathbb{Z}_q$. A set of $q$ predicates is a hyperedge if the
predicates have a common variable $x_i$ and their values $a_i$ are pairwise different.
```

The predicates of a hyperedge exclude all values of the common variable, so every assignment
violates one of them: the set $U(x)$ of the predicates that $x$ violates is a vertex cover.
Conversely, if $U$ is a vertex cover, then for every variable some value is not excluded by the
predicates outside $U$, and the assignment $x$ of these values has $U(x) \subseteq U$. The value
of $x$ for a set $\mathcal{P}$ of $m$ predicates is $1 - |U(x) \cap \mathcal{P}|/m$.

```{prf:theorem} From not-equal constraint satisfaction to vertex cover in hypergraphs
:label: thm-vertex-cover-linear-programs-hyper-vertex-cover
:enumerator: 6.16

For all $n$ and $k$, all $q \ge 1$ and all $c, s < 1$,

$$
\operatorname{fc}_+(\text{Not-Equal-CSP}(n, q, k), c, s)
  \le \operatorname{fc}_+ \Bigl( \mathrm{VertexCover}(H^*(n, q, k)), \frac{1 - s}{1 - c} \Bigr) .
$$
```

```{prf:corollary} Hardness in hypergraphs from the hardness of constraint satisfaction
:label: cor-vertex-cover-linear-programs-hyper-hardness
:enumerator: 6.16

For all $n$ and $k$, all $q \ge 1$ and all $\varepsilon \ge 0$ with
$(q^2 + q)\, \varepsilon < q$,

$$
\begin{aligned}
&\operatorname{fc}_+ \bigl( \mathrm{VertexCover}(H^*(n, q, k)),
  q - (q^2 + q)\, \varepsilon \bigr) \\
&\qquad \ge \operatorname{fc}_+ \bigl( \text{Not-Equal-CSP}(n, q, k),
    1 - \tfrac{1}{q} - \varepsilon, \varepsilon \bigr) .
\end{aligned}
$$
```

For $c = 1 - 1/q - \varepsilon$ and $s = \varepsilon$ the factor of the theorem is
$(1 - \varepsilon)/(1/q + \varepsilon) \ge q - (q^2 + q)\, \varepsilon$. Theorem 6.14 of the paper
states that the right side is at least $n^{\Omega(\log n / \log \log n)}$ for a suitable arity
and infinitely many $n$; with it the corollary gives Main Theorem 6.16.

:::{note}
**Differences from the paper.**
- Theorem 4.8, and with it Main Theorem 4.10 as an unconditional statement, rests on results
  that are not formalized: the integrality gaps of Charikar, Makarychev and Makarychev, the
  soundness of the test of Bansal and Khot, and the theorem of Chan, Lee, Raghavendra and
  Steurer. The entry proves the inequalities between the formulation complexities, which hold
  for all $n$, $k$, $c$ and $s$.
- Theorem 4.4 is stated with a lower bound on the costs in place of the optimum of the
  minimization problem and needs exactness only as an inequality for the instances with
  optimum at most $s$. The form for two maximization problems is stated as a theorem.
- The instances of vertex cover and independent set are given by sets of vertices instead of
  induced subgraphs, and the optimum is taken over the vertex covers and independent sets of
  the whole graph, as in Problems 4.5 and 4.6.
- An accepting configuration of a predicate with the set $S$ of variables is an assignment of
  all variables that is $0$ outside $S$, and a predicate is the pair of $S$ and the set of its
  two accepting configurations. The instances of the constraint satisfaction problem are the
  nonempty sets of predicates.
- The paper writes $\rho_2 = (2 - \varepsilon)/(2 - (1 - \varepsilon)) \ge 2 - 3 \varepsilon$
  for vertex cover and $\rho_2 = (1 - \varepsilon)/\varepsilon \ge 1/(2 \varepsilon)$ for
  independent set; the corollary passes to the smaller factors by monotonicity. For hypergraphs
  the paper writes $q - \Theta(\varepsilon)$, which is made explicit here.
- Lemma 5.1 is proved in the form $p^2 \le 2n$, and the linear program uses the bound
  $2 \sqrt{n}$ on the sum of the variables of the colour classes without rounding it down. The
  number of inequalities is $3n + 1$, counting one inequality $y_j \le 1$ for each of $n$
  possible colours.
- The values $a_i$ of a not-equal predicate are given by a function on all variables that is
  $0$ outside the set $S$.
:::

## Coverage

- **Covered.** Theorem 4.4 and its form for maximization problems; Problems 4.5, 4.6 and 4.7
  and Definition 2.1; the host graph of Definition 4.9 with its number of vertices; the
  reductions in the proof of Main Theorem 4.10; Lemmas 5.1 and 5.2 and Theorem 5.3;
  Definition 6.1, Problems 6.12 and 6.13, the host hypergraph of Definition 6.15 and the
  reduction in the proof of Main Theorem 6.16.
- **In the core.** Definitions 4.1 to 4.3, linear programming relaxations and reductions, are
  the formulation complexity and the reductions of
  [Extended formulations: the core](../extended-formulations-core/index.md).
- **Not covered.** The Sherali–Adams integrality gaps for the two constraint satisfaction
  problems: Section 3 with Lemmas 2.2, 2.3, 3.4 and 3.5 and Corollary 3.7, and Sections 6.1 and
  6.2 with Theorem 6.2; Theorems 4.8 and 6.14, which follow from them by the theorem of Chan,
  Lee, Raghavendra and Steurer; Theorem 1.1 and Main Theorems 4.10 and 6.16 as unconditional
  statements; Corollary 7.1 on semidefinite programs.

## The formal statements at a glance

```{include} ../_generated/verification/vertex-cover-linear-programs.md
```
