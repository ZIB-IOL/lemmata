---
title: "Affine reductions for LPs and SDPs [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/affine-reductions-lp-sdp.md
```

:::{note}
This entry formalizes results of the paper *Affine reductions for LPs and SDPs* by Gábor Braun,
Sebastian Pokutta and Daniel Zink [@braun2014affine; @braun2019affine], whose conference version is
*Inapproximability of combinatorial problems via small LPs and SDPs* [@braun2015inapproximability]:
the corollary on simple reductions between optimization problems (Corollary 4.4), in a corrected
form, the reductions from MaxCUT on graphs of bounded degree to vertex cover and independent set
(Theorem 5.3), the reductions from MaxCUT and Max-2-XOR to Max-2-CSP, Max-2-CONJSAT,
Max-$k$-SAT, MaxDICUT, Min-2-CNF deletion and MinUnCUT (Corollaries 6.4, 6.6 and 6.8 and Theorem
6.11), and the lower bounds for independent sets in the uniform model and for juntas (Remark 3.6 and
Examples 3.10 and 3.11). The framework of the paper (Sections 2 to 4: optimization problems,
formulation complexity, the factorization theorem and affine reductions) is part of the entry
[Extended formulations: the core](../extended-formulations-core/index.md). Numbers refer to the
arXiv version.
:::

:::{admonition} Errata
:class: warning

**Example 3.10.** The example concludes
$\operatorname{fc}(\mathcal{P}, C, \max) \ge 2^{n \rho / 8}$. The rows of the complete graphs
$K_U$ in the slack matrix form a shift of the unique disjointness pattern only for
$U \ne \emptyset$; the row of the empty graph is zero where the pattern requires the constant
$1/\rho$. Adding this row costs one, the difference between the LP rank and the nonnegative
rank, and the bound that follows is $2^{n \rho / 8} - 1$. The loss is real: for $n = 1$ the slack
matrix has the rows $(0, 0)$ and $(1/\rho, 1/\rho - 1)$, so the formulation complexity is $1$,
which is less than $2^{\rho / 8}$. In the same example the completeness guarantee is printed as
$C(G) = \rho^{-1} \operatorname{val}_G$; it is $\rho^{-1} \alpha(G)$.

**Example 3.11.** The functions $f_a(b) = a^\top b - 2 \binom{a^\top b}{2}$ are taken from
the family of nonnegative $k$-juntas. With $t = a^\top b$ one has $f_a(b) = t\,(2 - t)$, which is
negative for $t \ge 3$, so for $k \ge 3$ these functions are not nonnegative. The functions
$f_a + k^2 - 1 = k^2 - (t - 1)^2$ are nonnegative for $0 \le t \le k$ and have the same slack
matrix, since a constant changes the values and the maximum by the same amount. They are used
here.

**Corollary 4.4.** The corollary assumes $|\beta(f_1)| = (|\alpha| + \mu)\, |f_1|$ and sets the
completeness guarantee of the second problem to $C_2(f) = (\alpha \tau_1 + \mu)\, |f|$. In this
form it is false. Let the solutions be the vertices of the square $[-1, 1]^2$ and the instances
the four functions $\pm x_1$, $\pm x_2$, each of size $1$, with $\tau_1 = 1$. Maximizing them
exactly needs four inequalities. Take $\alpha = \mu = 1$ and the identity maps: the second
problem has the functions $\pm x_k + 1$, of size $2$, with $C_2 = 4$ and $\sigma_2 = 1$. Its
slack matrix has the entries $3 \mp x_k$, so its formulations are the polyhedra between the
square and its dilate by $3$, and a triangle is one of them. This is machine-checked
([](#prop-affine-reductions-lp-sdp-printed)). A reduction multiplies the size of an instance by
some factor $\nu$, which need not be $|\alpha| + \mu$, and the guarantees are divided by it: the
corollary holds with $|\beta(f_1)| = \nu\, |f_1|$,
$C_2(f) = \frac{\alpha \tau_1 + \mu}{\nu}\, |f|$ and, for exact reductions,
$\sigma_2 = \frac{\alpha \sigma_1 + \mu}{\nu}$. This is how the paper applies it. For vertex
cover (Theorem 5.3) it takes $\alpha = -1$ and $\mu = 2$, the sizes satisfy
$|\beta(f_1)| = 2\, |f_1|$ and not $3\, |f_1|$, and the guarantees are
$\frac{1 + \varepsilon}{2}$ and $\frac{3/2 - \varepsilon}{2}$ times the size.

**Remark 4.3.** The vector $t$ of the matrix form $M_1 = R\, M_2\, C + t\, \mathbb{1}$ of a
reduction is printed as $t(f) = C_2(f_1) + \mu(f_1) - \sum_f b_{f_1, f}\, C(f)$. It is
$t(f_1) = C_1(f_1) - \mu(f_1) - \sum_f b_{f_1, f}\, C_2(f)$, which is nonnegative by the
condition on the completeness guarantees in Definition 4.1.

**Theorem 5.3, the proof.** The proof for vertex cover ends with the complexity
$\operatorname{fc}(\mathrm{VertexCover}(G)_{2\Delta - 1}, 3/2 - 2\varepsilon,
1 + 2\varepsilon)$. The guarantees that the reduction gives are those written out at the
beginning of the proof and in the statement, $(1/2 + \varepsilon/2)\, |V(H)|$ for completeness
and $(3/4 - \varepsilon/2)\, |V(H)|$ for soundness. In terms of the number of edges of the
MaxCUT instance these are $1 + \varepsilon$ and $3/2 - \varepsilon$, in this order.

**Theorem 6.11, the proof.** For Min-2-CNF deletion the proof replaces the constraint
$x_i \oplus x_j = 1$ of an edge by the clauses $x_i \lor \neg x_j$ and $\neg x_i \lor x_j$. Both
hold if the edge is not cut, and exactly one fails if it is cut. So the number of violated
clauses is the number of cut edges, and not the number of edges minus the number of cut edges
as the proof concludes. The clauses with this property are $x_i \lor x_j$ and
$\neg x_i \lor \neg x_j$, those of Corollary 6.6, and they are used here.
:::

The first lower bounds on the size of linear programs for combinatorial problems were proved
polytope by polytope, and every new problem needed its own polytope and its own slack matrix.
Braun, Pokutta and Zink replace the polytope by the problem. An optimization problem has
instances and feasible solutions, and a linear or semidefinite program for it has to encode
both: a point for every solution and an affine function for every instance. The least size of
such a program with given approximation guarantees is the *formulation complexity* of the
problem, and by the factorization theorem it is the LP rank or the SDP rank of the slack matrix
of the problem. No encoding is fixed in advance, so a lower bound holds for all linear programs
at once.

In this setting a reduction between two problems needs no polyhedral construction. If the
instances of one problem are nonnegative combinations of instances of a second, and its
solutions are convex combinations of solutions of the second, then every program for the second
problem is one for the first (Proposition 4.2 of the paper, proved in the core). One hard
problem then gives many. The paper starts from MaxCUT. By the theorem of Chan, Lee, Raghavendra
and Steurer [@chan2016approximate] and the Sherali–Adams integrality gaps of Charikar,
Makarychev and Makarychev [@charikar2009integrality], no linear program of size
$n^{o(\log n / \log \log n)}$ for MaxCUT on $n$ vertices certifies the value
$(1 - \varepsilon)\, |E|$ on all graphs whose maximum cut has at most
$(1/2 + \varepsilon)\, |E|$ edges (Theorem 4.5 of the paper). Reductions carry this to vertex
cover, independent set and a list of constraint satisfaction problems.

This entry formalizes the reductions. Each of them is an inequality between two formulation
complexities that holds for linear and for semidefinite programs and for all values of the
guarantees. The hardness of MaxCUT itself is not formalized, so the lower bounds of the paper
are the statements below combined with Theorem 4.5.

## Simple reductions

In the notation of the core, an optimization problem $\mathcal{P}$ has values
$\operatorname{val}_f(s)$ for instances $f$ and solutions $s$ and is a maximization or a
minimization problem. For a completeness guarantee $C$ and a soundness guarantee $S$,
$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}, C, S)$ is the least number of inequalities of a
linear program with a point $x^s$ for every solution and an affine function $w^f$ for every
instance $f$ whose optimum is bounded by $S(f)$, such that $w^f(x^s) = \operatorname{val}_f(s)$
and the optimum of $w^f$ over the program is bounded by $C(f)$. For
$\operatorname{fc}_{\mathrm{SDP}}$ the program is semidefinite and its size is the size of its
matrices. Most reductions map instances to instances and solutions to solutions. Guarantees are
usually proportional to a size $|f|$ of the instance, such as the number of its edges or
clauses.

```{prf:corollary} Simple reductions
:label: cor-affine-reductions-lp-sdp-simple
:enumerator: 4.4

Let $\mathcal{P}_1$ and $\mathcal{P}_2$ be optimization problems with sizes $|f|$ of their
instances. Let $\beta$ map the instances and $\gamma$ the solutions of $\mathcal{P}_1$ to those
of $\mathcal{P}_2$, with

$$
\operatorname{val}_{\beta(f)}(\gamma(s)) = \alpha \operatorname{val}_f(s) + \mu\, |f|
\qquad \text{and} \qquad |\beta(f)| = \nu\, |f| ,
$$

where $\nu \ne 0$, and where $\alpha \gt 0$ if both problems are maximization problems or both
are minimization problems, and $\alpha \lt 0$ otherwise. Let $\beta$ map the instances that
satisfy the soundness guarantee $S_1$ to instances that satisfy $S_2$. Then for

$$
C_1(f) = \tau_1\, |f| \qquad \text{and} \qquad C_2(g) = \frac{\alpha \tau_1 + \mu}{\nu}\, |g|
$$

one has
$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_1, C_1, S_1) \le
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_2, C_2, S_2)$ and
$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_1, C_1, S_1) \le
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_2, C_2, S_2)$.
```

The two conditions give $C_2(\beta(f)) = (\alpha \tau_1 + \mu)\, |f|$, hence

$$
C_2(\beta(f)) - \operatorname{val}_{\beta(f)}(\gamma(s))
  = \alpha\, \bigl(C_1(f) - \operatorname{val}_f(s)\bigr) .
$$

So the slack matrix of $\mathcal{P}_1$ is a submatrix of the slack matrix of $\mathcal{P}_2$,
with rows $\beta(f)$ and columns $\gamma(s)$, up to the positive factor $1/|\alpha|$; the sign of
$\alpha$ accounts for the sign in the slack of a minimization problem. Selecting rows and columns
and scaling rows does not increase the LP rank or the SDP rank. In the core this is the theorem
on reductions by maps.

```{prf:proposition} Exact simple reductions
:label: prop-affine-reductions-lp-sdp-exact
:nonumber:

In [](#cor-affine-reductions-lp-sdp-simple), let $S_1(f) = \sigma_1\, |f|$, and let the reduction
be exact: for every instance $f$ of $\mathcal{P}_1$, every solution of $\mathcal{P}_2$ is, on
the instance $\beta(f)$, no better than $\gamma(s)$ for some solution $s$ of $\mathcal{P}_1$.
Then the conclusion holds with

$$
S_2(g) = \frac{\alpha \sigma_1 + \mu}{\nu}\, |g| .
$$
```

If the values of $f$ are bounded by $\sigma_1 |f|$, the values of $\beta(f)$ at the solutions
$\gamma(s)$ are bounded by $(\alpha \sigma_1 + \mu)\, |f|$, and by exactness so are all values of
$\beta(f)$. So $\beta$ maps instances that satisfy $S_1$ to instances that satisfy $S_2$.

```{prf:proposition} The printed form of the corollary
:label: prop-affine-reductions-lp-sdp-printed
:nonumber:

There are two maximization problems $\mathcal{P}_1$, $\mathcal{P}_2$ with the same four
instances and the same four solutions, sizes $|f|_1 \ge 0$ and $|f|_2$ of the instances, and
numbers $\alpha \gt 0$, $\mu$, $\tau_1$ and $\sigma_2 \ge 0$, such that for all $f$ and $s$

$$
\operatorname{val}^{(2)}_f(s) = \alpha \operatorname{val}^{(1)}_f(s) + \mu\, |f|_1 , \qquad
|f|_2 = (|\alpha| + \mu)\, |f|_1 , \qquad \operatorname{val}^{(2)}_f(s) \le \sigma_2\, |f|_2 ,
$$

but

$$
\operatorname{fc}_{\mathrm{LP}}\bigl(\mathcal{P}_2, (\alpha \tau_1 + \mu)\, |f|_2,
  \sigma_2\, |f|_2\bigr)
\lt \operatorname{fc}_{\mathrm{LP}}\bigl(\mathcal{P}_1, \tau_1 |f|_1, \tau_1 |f|_1\bigr) .
$$
```

These are the hypotheses of the corollary as printed, for the identity maps, and its conclusion
fails. The example is the one of the erratum above. The solutions are the vertices
$x \in \{-1, 1\}^2$ of the square and the instances are the functions $\pm x_1$ and $\pm x_2$,
with sizes $|f|_1 = 1$ and with $\alpha = \mu = \tau_1 = \sigma_2 = 1$.

- The slack matrix of $\mathcal{P}_1$ has the entries $1 \mp x_k$, which are $0$ or $2$. It is
  the slack matrix of the square. Two opposite rows add up to the constant $2$, so its LP rank
  is its nonnegative rank, and it has a fooling set of four entries: the rows $x_1$, $-x_1$,
  $x_2$, $-x_2$ with the vertices $(-1, 1)$, $(1, -1)$, $(-1, -1)$, $(1, 1)$. So the formulation
  complexity is at least $4$.
- The slack matrix of $\mathcal{P}_2$ has the entries $4 - (\pm x_k + 1) = 3 \mp x_k$. The
  triangle with the inequalities $u_1 = x_2 + 1 \ge 0$, $u_2 = 2 - x_1 - x_2 \ge 0$ and
  $u_3 = 2 + x_1 - x_2 \ge 0$ contains the square, and

  $$
  \begin{aligned}
  3 - x_1 &= u_1 + u_2, & 3 + x_1 &= u_1 + u_3, \\
  3 - x_2 &= \tfrac{1}{2}(u_2 + u_3) + 1, & 3 + x_2 &= u_1 + 2
  \end{aligned}
  $$

  is an LP factorization with three terms. So the formulation complexity is at most $3$.

## Constraint satisfaction problems

```{prf:definition} Maximum constraint satisfaction problems
:label: def-affine-reductions-lp-sdp-max-csp
:enumerator: 2.2

Let $(C_c)_{c \in \Gamma}$ be a family of constraints, Boolean functions on a set of solutions.
The instances of the maximum constraint satisfaction problem of the family are the finite
subsets $L \subseteq \Gamma$, and the value of $L$ at a solution $s$ is the number of
constraints of $L$ that $s$ satisfies,

$$
\operatorname{val}_L(s) = |\{c \in L : C_c(s) = 1\}| .
$$
```

```{prf:definition} Minimum constraint satisfaction problems
:label: def-affine-reductions-lp-sdp-min-csp
:enumerator: 6.9

In the minimum constraint satisfaction problem of the family, the value of an instance $L$ at a
solution $s$ is the number of constraints of $L$ that $s$ violates,
$|\{c \in L : C_c(s) = 0\}|$, and it is to be minimized.
```

```{prf:definition} Proportional guarantees
:label: def-affine-reductions-lp-sdp-scaled
:nonumber:

The size of an instance $L$ is its number $|L|$ of constraints, and the guarantees are of the
form $\tau\, |L|$.
```

```{prf:definition} LP formulation complexity of a maximum problem
:label: def-affine-reductions-lp-sdp-fc-max
:nonumber:

For a maximum constraint satisfaction problem $\mathcal{P}$,
$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}, \tau, \sigma)$ is its LP formulation complexity
with the completeness guarantee $\tau\, |L|$ and the soundness guarantee $\sigma\, |L|$: the
program has to certify that the value is at most $\tau\, |L|$ on all instances $L$ of which no
solution satisfies more than $\sigma\, |L|$ constraints.
```

```{prf:definition} SDP formulation complexity of a maximum problem
:label: def-affine-reductions-lp-sdp-fc-max-sdp
:nonumber:

$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}, \tau, \sigma)$ is the SDP formulation complexity
of the maximum constraint satisfaction problem $\mathcal{P}$ with the same guarantees.
```

```{prf:definition} LP formulation complexity of a minimum problem
:label: def-affine-reductions-lp-sdp-fc-min
:nonumber:

For a minimum constraint satisfaction problem $\mathcal{P}$,
$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}, \tau, \sigma)$ is its LP formulation complexity
with the completeness guarantee $\tau\, |L|$ and the soundness guarantee $\sigma\, |L|$: the
program has to certify that the value is at least $\tau\, |L|$ on all instances $L$ of which
every solution violates at least $\sigma\, |L|$ constraints.
```

```{prf:definition} SDP formulation complexity of a minimum problem
:label: def-affine-reductions-lp-sdp-fc-min-sdp
:nonumber:

$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}, \tau, \sigma)$ is the SDP formulation complexity
of the minimum constraint satisfaction problem $\mathcal{P}$ with the same guarantees.
```

A lower bound on $\operatorname{fc}(\mathcal{P}, \tau, \sigma)$ is a lower bound on the size of
the programs that approximate $\mathcal{P}$ within the factor $\sigma / \tau$, which is at most
$1$ for a maximum problem and at least $1$ for a minimum problem. The problems below have the
assignments $s \in \{0, 1\}^n$ of $n$ Boolean variables $x_1, \dots, x_n$ as solutions.

```{prf:definition} MaxCUT
:label: def-affine-reductions-lp-sdp-maxcut
:enumerator: 2.4

The constraints of MaxCUT are the edges $\{i, j\}$ of the complete graph on the $n$ variables.
An assignment satisfies the edge if $x_i \ne x_j$. An instance is a graph on $n$ vertices, and
its value is the number of edges in the cut of the assignment.
```

```{prf:definition} Max-2-XOR
:label: def-affine-reductions-lp-sdp-xor
:enumerator: 2.3

The constraints of Max-2-XOR are the equations $x_i \oplus x_j = b$ for $i \lt j$ and
$b \in \{0, 1\}$.
```

```{prf:definition} Max-2-CSP
:label: def-affine-reductions-lp-sdp-binary
:enumerator: 6.3

The constraints of Max-2-CSP are all Boolean functions of the assignment that depend on at most
two variables.
```

```{prf:definition} Max-2-CONJSAT
:label: def-affine-reductions-lp-sdp-conj
:enumerator: 6.3

The constraints of Max-2-CONJSAT are the conjunctions $l_1 \land l_2$ of two literals, where a
literal is a variable or its negation.
```

```{prf:definition} Max-k-SAT
:label: def-affine-reductions-lp-sdp-sat
:enumerator: 6.5

The constraints of Max-$k$-SAT are the clauses with at most $k$ literals. A clause is a set of
literals and is satisfied if one of its literals is true.
```

```{prf:definition} MaxDICUT
:label: def-affine-reductions-lp-sdp-dicut
:enumerator: 6.7

The constraints of MaxDICUT are the arcs $(i, j)$ with $i \ne j$. An assignment satisfies the
arc if $x_i = 0$ and $x_j = 1$, that is, the constraint is $\neg x_i \land x_j$.
```

The two minimum problems of the paper are Min-2-CNF deletion, the minimum problem of the clauses
with at most two literals, and MinUnCUT, the minimum problem of the constraints of Max-2-XOR
(Example 6.10).

## Reductions from MaxCUT

In all reductions the solutions are not changed, so $\gamma$ is the identity and every
reduction is exact. An instance is transformed constraint by constraint: each constraint is
replaced by one or two constraints of the target problem, and the number of satisfied new
constraints is an affine function of the truth value of the old one. Summing over the
constraints gives the conditions of [](#cor-affine-reductions-lp-sdp-simple), with $\nu = 1$ or
$\nu = 2$.

```{prf:proposition} MaxCUT and Max-2-XOR
:label: prop-affine-reductions-lp-sdp-cut-xor
:nonumber:

For all $n$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}, \tau, \sigma) \le
\operatorname{fc}(\text{Max-2-XOR}, \tau, \sigma)
$$

for $\operatorname{fc} = \operatorname{fc}_{\mathrm{LP}}$ and for
$\operatorname{fc} = \operatorname{fc}_{\mathrm{SDP}}$.
```

A graph is the instance of Max-2-XOR with the constraints $x_i \oplus x_j = 1$ of its edges
(Section 2 of the paper).

```{prf:corollary} Max-2-CSP
:label: cor-affine-reductions-lp-sdp-binary
:enumerator: 6.4

For all $n$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\text{Max-2-XOR}, \tau, \sigma) \le
\operatorname{fc}(\text{Max-2-CSP}, \tau, \sigma)
$$

for LP and SDP formulation complexity.
```

Different equations $x_i \oplus x_j = b$ are different functions of the assignment: the value at
the assignment zero gives $b$, and the values at the assignments with a single one give $i$ and
$j$. So Max-2-XOR is a subproblem of Max-2-CSP.

```{prf:corollary} Max-2-CONJSAT
:label: cor-affine-reductions-lp-sdp-conj
:enumerator: 6.4

For all $n$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\text{Max-2-XOR}, \tau, \sigma) \le
\operatorname{fc}\bigl(\text{Max-2-CONJSAT}, \tfrac{\tau}{2}, \tfrac{\sigma}{2}\bigr)
$$

for LP and SDP formulation complexity.
```

The equation $x_i \oplus x_j = 1$ is replaced by the two conjunctions $x_i \land \neg x_j$ and
$\neg x_i \land x_j$ of its disjunctive normal form, and $x_i \oplus x_j = 0$ by
$x_i \land x_j$ and $\neg x_i \land \neg x_j$. At most one of the two conjunctions holds, and
one holds exactly if the equation does. So $\alpha = 1$, $\mu = 0$ and $\nu = 2$.

```{prf:corollary} Max-k-SAT
:label: cor-affine-reductions-lp-sdp-sat
:enumerator: 6.6

For all $n$, $k \ge 2$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}, \tau, \sigma) \le
\operatorname{fc}\bigl(\text{Max-}k\text{-SAT}, \tfrac{1 + \tau}{2},
  \tfrac{1 + \sigma}{2}\bigr)
$$

for LP and SDP formulation complexity.
```

The edge $\{i, j\}$ is replaced by the clauses $x_i \lor x_j$ and $\neg x_i \lor \neg x_j$. Both
hold if the edge is cut, and exactly one holds otherwise. So $\alpha = 1$, $\mu = 1$ and
$\nu = 2$. A clause with at most two literals is a clause with at most $k$ literals.

```{prf:corollary} MaxDICUT
:label: cor-affine-reductions-lp-sdp-dicut
:enumerator: 6.8

For all $n$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}, \tau, \sigma) \le
\operatorname{fc}\bigl(\mathrm{MaxDICUT}, \tfrac{\tau}{2}, \tfrac{\sigma}{2}\bigr)
$$

for LP and SDP formulation complexity.
```

The edge $\{i, j\}$ is replaced by the two arcs $(i, j)$ and $(j, i)$. One of them is satisfied
if the edge is cut, and none otherwise. So $\alpha = 1$, $\mu = 0$ and $\nu = 2$.

```{prf:theorem} Min-2-CNF deletion
:label: thm-affine-reductions-lp-sdp-min-cnf
:enumerator: 6.11

For all $n$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}, \tau, \sigma) \le
\operatorname{fc}\bigl(\text{Min-2-CNF deletion}, \tfrac{1 - \tau}{2},
  \tfrac{1 - \sigma}{2}\bigr)
$$

for LP and SDP formulation complexity.
```

The clauses are those of Max-$k$-SAT above. None of the two clauses of an edge is violated if
the edge is cut, and exactly one is violated otherwise, so the number of violated clauses is
$|L|$ minus the number of cut edges: $\alpha = -1$, $\mu = 1$ and $\nu = 2$.

```{prf:theorem} MinUnCUT
:label: thm-affine-reductions-lp-sdp-min-uncut
:enumerator: 6.11

For all $n$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}, \tau, \sigma) \le
\operatorname{fc}(\mathrm{MinUnCUT}, 1 - \tau, 1 - \sigma)
$$

for LP and SDP formulation complexity.
```

The violated constraints $x_i \oplus x_j = 1$ are the edges that are not cut, so $\alpha = -1$,
$\mu = 1$ and $\nu = 1$.

## Vertex cover and independent set

Vertex cover is not a constraint satisfaction problem, and it was the first problem of this kind
with a lower bound for linear programs: the factor $3/2$ here was later improved to $2$ by
Bazzi, Fiorini, Pokutta and Svensson [@bazzi2019small], see the entry
[No small linear program approximates vertex cover within a factor 2 − ε](../vertex-cover-linear-programs/index.md).
The paper fixes one graph $G$ and takes its induced subgraphs as instances. The source problem
is MaxCUT on graphs of bounded degree, for which Theorem 4.5 also holds, so that the instances
of vertex cover have bounded degree as well.

```{prf:definition} Degrees
:label: def-affine-reductions-lp-sdp-edge-degree
:nonumber:

The degree of a vertex $v$ in a graph on $n$ vertices with the edge set $L$ is the number of
edges of $L$ that contain $v$.
```

```{prf:definition} MaxCUT on graphs of bounded degree
:label: def-affine-reductions-lp-sdp-fc-maxcut-deg
:enumerator: 2.4

$\mathrm{MaxCUT}_\Delta$ is the restriction of MaxCUT to the graphs of maximum degree at most
$\Delta$, and $\operatorname{fc}_{\mathrm{LP}}(\mathrm{MaxCUT}_\Delta, \tau, \sigma)$ is its LP
formulation complexity with the guarantees $\tau\, |E|$ and $\sigma\, |E|$.
```

```{prf:definition} MaxCUT on graphs of bounded degree, semidefinite case
:label: def-affine-reductions-lp-sdp-fc-maxcut-deg-sdp
:nonumber:

$\operatorname{fc}_{\mathrm{SDP}}(\mathrm{MaxCUT}_\Delta, \tau, \sigma)$ is the SDP formulation
complexity of $\mathrm{MaxCUT}_\Delta$ with the same guarantees.
```

```{prf:definition} Induced subgraphs of bounded degree
:label: def-affine-reductions-lp-sdp-induced-degree
:nonumber:

A set $W$ of vertices of a graph $G$ induces a subgraph of maximum degree at most $\Delta$ if
every vertex of $W$ has at most $\Delta$ neighbours in $W$.
```

```{prf:definition} Vertex cover
:label: def-affine-reductions-lp-sdp-fc-vertex-cover
:enumerator: 5.1

For a graph $G$, the feasible solutions of $\mathrm{VertexCover}(G)_\Delta$ are the vertex
covers $U$ of $G$, and the instances are the sets $W$ of vertices that induce a subgraph of
maximum degree at most $\Delta$, with the cost $|U \cap W|$, which is to be minimized.
$\operatorname{fc}_{\mathrm{LP}}(\mathrm{VertexCover}(G)_\Delta, \tau, \sigma)$ is its LP
formulation complexity with the guarantees $\tau\, |W|$ and $\sigma\, |W|$.
```

```{prf:definition} Vertex cover, semidefinite case
:label: def-affine-reductions-lp-sdp-fc-vertex-cover-sdp
:nonumber:

$\operatorname{fc}_{\mathrm{SDP}}(\mathrm{VertexCover}(G)_\Delta, \tau, \sigma)$ is the SDP
formulation complexity of $\mathrm{VertexCover}(G)_\Delta$ with the same guarantees.
```

```{prf:definition} Independent set
:label: def-affine-reductions-lp-sdp-fc-independent-set
:enumerator: 5.2

The feasible solutions of $\mathrm{IndependentSet}(G)_\Delta$ are the independent sets $I$ of
$G$, and the instances are the sets $W$ of vertices that induce a subgraph of maximum degree at
most $\Delta$, with the value $|I \cap W|$, which is to be maximized.
$\operatorname{fc}_{\mathrm{LP}}(\mathrm{IndependentSet}(G)_\Delta, \tau, \sigma)$ is its LP
formulation complexity with the guarantees $\tau\, |W|$ and $\sigma\, |W|$.
```

```{prf:definition} Independent set, semidefinite case
:label: def-affine-reductions-lp-sdp-fc-independent-set-sdp
:nonumber:

$\operatorname{fc}_{\mathrm{SDP}}(\mathrm{IndependentSet}(G)_\Delta, \tau, \sigma)$ is the SDP
formulation complexity of $\mathrm{IndependentSet}(G)_\Delta$ with the same guarantees.
```

Every vertex cover of $G$ meets $W$ in a vertex cover of the induced subgraph, and every vertex
cover of the induced subgraph arises in this way, so the optimum of the instance $W$ is the
vertex cover number of the induced subgraph; in the same way for independent sets.

```{prf:definition} The conflict graph
:label: def-affine-reductions-lp-sdp-conflict-graph
:nonumber:

The vertices of the conflict graph $G_n$ are the partial assignments of two variables $x_i$,
$x_j$ with $i \lt j$ that satisfy $x_i \oplus x_j = 1$: for every pair there are two of them,
$(x_i, x_j) = (1, 0)$ and $(x_i, x_j) = (0, 1)$. Two vertices are adjacent if they give
different values to some variable.
```

```{prf:proposition} The size of the conflict graph
:label: prop-affine-reductions-lp-sdp-conflict-card
:nonumber:

The conflict graph $G_n$ has $n (n - 1)$ vertices.
```

```{prf:proposition} Bounded degree is a restriction
:label: prop-affine-reductions-lp-sdp-maxcut-deg
:nonumber:

For all $n$, $\Delta$, $\tau$ and $\sigma$,
$\operatorname{fc}(\mathrm{MaxCUT}_\Delta, \tau, \sigma) \le
\operatorname{fc}(\mathrm{MaxCUT}, \tau, \sigma)$ for LP and SDP formulation complexity.
```

```{prf:theorem} Vertex cover
:label: thm-affine-reductions-lp-sdp-vertex-cover
:enumerator: 5.3

For all $n$, $\Delta$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}_\Delta, \tau, \sigma) \le
\operatorname{fc}\bigl(\mathrm{VertexCover}(G_n)_{2\Delta - 1}, 1 - \tfrac{\tau}{2},
  1 - \tfrac{\sigma}{2}\bigr)
$$

for LP and SDP formulation complexity.
```

A graph $K$ on the $n$ variables is mapped to the set $H(K)$ of the partial assignments of its
edges, with $|H(K)| = 2\, |E(K)|$, and an assignment $s$ to the set $\gamma(s)$ of the partial
assignments that $s$ does not extend. Two partial assignments that $s$ extends are not adjacent,
so $\gamma(s)$ is a vertex cover. For a cut edge $s$ extends exactly one of the two partial
assignments, and for an edge that is not cut none, so

$$
|\gamma(s) \cap H(K)| = 2\, |E(K)| - \operatorname{val}_K(s) ,
$$

which is [](#cor-affine-reductions-lp-sdp-simple) with $\alpha = -1$, $\mu = 2$ and $\nu = 2$.
The reduction is exact: the complement of a vertex cover $U$ consists of pairwise non-adjacent
partial assignments, which have a common extension $s$, and then $\gamma(s) \subseteq U$. For
the degrees, a partial assignment of the edge $\{i, j\}$ is adjacent to the other partial
assignment of this edge and to exactly one partial assignment of every other edge of $K$ at $i$
or at $j$. This gives at most $2\Delta - 1$ neighbours in $H(K)$.

```{prf:theorem} Independent set
:label: thm-affine-reductions-lp-sdp-independent-set
:enumerator: 5.3

For all $n$, $\Delta$, $\tau$ and $\sigma$,

$$
\operatorname{fc}(\mathrm{MaxCUT}_\Delta, \tau, \sigma) \le
\operatorname{fc}\bigl(\mathrm{IndependentSet}(G_n)_{2\Delta - 1}, \tfrac{\tau}{2},
  \tfrac{\sigma}{2}\bigr)
$$

for LP and SDP formulation complexity.
```

Here an assignment $s$ is mapped to the set of the partial assignments that it extends, an
independent set that meets $H(K)$ in $\operatorname{val}_K(s)$ vertices, so $\alpha = 1$,
$\mu = 0$ and $\nu = 2$. Every independent set has a common extension and is contained in the
image of this extension.

## The guarantees of the paper

With the guarantees $\tau = 1 - \varepsilon$ and $\sigma = 1/2 + \varepsilon$ of Theorem 4.5 for
MaxCUT, the reductions give the following guarantees and approximation factors, which are those
of the paper with $\varepsilon / 2$ in place of $\varepsilon$ where the size doubles.

| Problem | Completeness | Soundness | Factor |
|---|---|---|---|
| Vertex cover | $1/2 + \varepsilon/2$ | $3/4 - \varepsilon/2$ | $3/2 - O(\varepsilon)$ |
| Independent set | $1/2 - \varepsilon/2$ | $1/4 + \varepsilon/2$ | $1/2 + O(\varepsilon)$ |
| Max-2-CSP | $1 - \varepsilon$ | $1/2 + \varepsilon$ | $1/2 + O(\varepsilon)$ |
| Max-2-CONJSAT, MaxDICUT | $1/2 - \varepsilon/2$ | $1/4 + \varepsilon/2$ | $1/2 + O(\varepsilon)$ |
| Max-$k$-SAT, $k \ge 2$ | $1 - \varepsilon/2$ | $3/4 + \varepsilon/2$ | $3/4 + O(\varepsilon)$ |
| Min-2-CNF deletion | $\varepsilon/2$ | $1/4 - \varepsilon/2$ | any constant |
| MinUnCUT | $\varepsilon$ | $1/2 - \varepsilon$ | any constant |

For semidefinite programs the paper assumes that MaxCUT is hard with soundness
$c_{\mathrm{GW}} + \varepsilon$, where $c_{\mathrm{GW}} \approx 0.878$ is the constant of
Goemans and Williamson (Conjecture 4.6). The inequalities above transfer this assumption in the
same way, with $c_{\mathrm{GW}}$ in place of $1/2$.

## Lower bounds from unique disjointness

Two examples of the paper are lower bounds without any assumption. Both read off a matrix with
the pattern of unique disjointness from the slack matrix of the problem, with rows and columns
indexed by subsets $a$, $b$ of an $n$-element set and prescribed entries at the pairs with
$|a \cap b| \le 1$. Since the formulation complexity is a property of the slack matrix, the
bounds hold for every linear encoding of the problem.

```{prf:remark} Rows with zeros
:label: rem-affine-reductions-lp-sdp-row-zeros
:enumerator: 3.6

If every row of a matrix $M$ has a zero entry, then
$\operatorname{rank}_{\mathrm{LP}} M = \operatorname{rank}_+ M$ and
$\operatorname{rank}_{\mathrm{SDP}} M = \operatorname{rank}_{\mathrm{psd}} M$.
```

In an LP factorization $M = TU + \mu \mathbb{1}^\top$ a zero entry in the row $i$ forces
$\mu_i = 0$, since all terms are nonnegative. This is the case of the slack matrix of a polytope,
and of an exact problem in which every instance attains its optimum.

```{prf:definition} The uniform model for independent sets
:label: def-affine-reductions-lp-sdp-indep-value
:nonumber:

The instances are the graphs $G$ whose vertex set is a subset of $\{1, \dots, n\}$, the
solutions are the subsets $S$ of $\{1, \dots, n\}$, and

$$
\operatorname{val}_G(S) = |V(G) \cap S| - |E(G[S])| ,
$$

the number of vertices of $G$ in $S$ minus the number of edges of $G$ with both end points in
$S$.
```

```{prf:definition} The optimum in the uniform model
:label: def-affine-reductions-lp-sdp-indep-opt
:nonumber:

$\alpha(G) = \max_S \operatorname{val}_G(S)$.
```

Removing one end point of every edge inside $S$ leaves an independent set with at least
$\operatorname{val}_G(S)$ vertices, and for an independent set the value is its size, so
$\alpha(G)$ is the independence number of $G$. The model is uniform: one program has to work for
all graphs, and a graph is an instance, not a set of weights.

```{prf:example} Independent sets in the uniform model
:label: ex-affine-reductions-lp-sdp-independent-set
:enumerator: 3.10

For $0 \lt \rho \le 1$ and all $n$,

$$
\operatorname{fc}_{\mathrm{LP}}\bigl(\mathcal{P}_n, \rho^{-1} \alpha, \alpha\bigr)
\ge 2^{n \rho / 8} - 1 ,
$$

where $\mathcal{P}_n$ is the maximum independent set problem in the uniform model on $n$
vertices, with the completeness guarantee $\rho^{-1} \alpha(G)$ and the soundness guarantee
$\alpha(G)$.
```

For the complete graph $K_U$ on a nonempty set $U$ the value of $S$ is $0$ if $S$ is disjoint
from $U$, it is $1$ if $S$ meets $U$ in one vertex, and it is never more than $1$: a set $A$ of
vertices of a complete graph spans at least $|A| - 1$ edges. So $\alpha(K_U) = 1$, and the slack
of the row $K_U$ is $\rho^{-1}$ at the sets disjoint from $U$ and $\rho^{-1} - 1$ at the sets
that meet $U$ in one vertex. With a constant row $\rho^{-1}$ for $U = \emptyset$ these rows form
a nonnegative matrix with the pattern of the theorem on shifts of unique disjointness in
[Common information and unique disjointness](../common-information-unique-disjointness/index.md),
whose nonnegative rank is at least $2^{n / (8 \rho^{-1})}$. A constant row does not change the
LP rank, and the LP rank is at least the nonnegative rank minus one. For
$\rho = n^{-(1 - \varepsilon)}$ the bound is $2^{n^{\varepsilon} / 8} - 1$: no linear program
of subexponential size approximates the independence number within $n^{1 - \varepsilon}$ in
this model.

```{prf:definition} Juntas
:label: def-affine-reductions-lp-sdp-junta
:nonumber:

A nonnegative $k$-junta is a function $f \colon \{0, 1\}^n \to \mathbb{R}_{\ge 0}$ that depends
on at most $k$ of the $n$ variables.
```

```{prf:definition} The maximum of a junta
:label: def-affine-reductions-lp-sdp-junta-max
:nonumber:

The maximum of a junta $f$ is $\max_s f(s)$ over the assignments $s \in \{0, 1\}^n$. In the
problem of maximizing nonnegative $k$-juntas the instances are the juntas, the solutions are the
assignments, the value is $f(s)$, and both guarantees are the maximum.
```

```{prf:example} Juntas
:label: ex-affine-reductions-lp-sdp-juntas
:enumerator: 3.11

For $1 \le k \le n$, every linear program that maximizes the nonnegative $k$-juntas on $n$
variables exactly has at least

$$
\binom{n}{k} \Big/ 2^k
$$

inequalities.
```

For a set $a$ of $k$ variables let $g_a(s) = k^2 - (t - 1)^2$, where $t$ is the number of
variables of $a$ that are true in $s$. This is a nonnegative $k$-junta with maximum $k^2$, and
its slack at the assignment with the set $b$ of true variables is $(1 - |a \cap b|)^2$. Every
row has a zero, so by [](#rem-affine-reductions-lp-sdp-row-zeros) the formulation complexity is
at least the nonnegative rank of these rows, which is at least the number of rectangles needed
to cover their support. There are $\binom{n}{k}\, 2^{n - k}$ pairs of a set $a$ with $k$
elements and a set $b$ disjoint from it, and by the counting lemma of Kaibel and Weltge
[@kaibel2015short], proved in the entry
[Extended formulations: the core](../extended-formulations-core/index.md),
a rectangle in the support contains at most $2^n$ of them. The Sherali–Adams relaxation of
level $k$ has $O(n^k)$ inequalities, so for constant $k$ the bound is tight up to a constant
factor; this upper bound is not formalized.

:::{admonition} Stronger than the paper
:class: tip

- **Theorem 5.3, Corollaries 6.4, 6.6 and 6.8 and Theorem 6.11.** The reductions are proved as
  inequalities between formulation complexities for all completeness and soundness guarantees
  $\tau$ and $\sigma$, for LPs and for SDPs
  ([](#thm-affine-reductions-lp-sdp-vertex-cover), [](#cor-affine-reductions-lp-sdp-binary)).
  The paper states their consequences for the guarantees of Theorem 4.5 and Conjecture 4.6.
- **Corollary 4.4.** In its corrected form the corollary holds for two problems of either kind,
  where the paper lets the first be a maximization problem, and for arbitrary soundness
  guarantees ([](#cor-affine-reductions-lp-sdp-simple)).
:::

:::{note}
**Differences from the paper.**
- Corollary 4.4 has the factor $\nu$ of the sizes as a parameter; see the erratum above. The
  sizes need not be nonnegative.
- Instances have weights $0$ and $1$: they are sets of constraints. The paper defines constraint
  satisfaction problems with nonnegative weights, restricts to weights $0$ and $1$ after
  Definition 2.2 and uses general weights in the proof of Theorem 6.11. A problem with weights
  $0$ and $1$ is a subproblem of the weighted one, so a lower bound for it is the stronger
  statement.
- Constraints are indexed by their syntactic form: pairs $i \lt j$ for edges and equations,
  ordered pairs of literals for conjunctions, sets of at most $k$ literals for clauses (the
  empty clause included), ordered pairs for arcs. The constraints of Max-2-CSP are indexed by
  the functions themselves.
- Max-$k$-XOR (Definition 2.3) is defined for $k = 2$ only, the case used in the reductions.
- In Example 3.10 a graph is a set of vertices with a set of edges between them, and the
  optimum is defined as the largest value; that it is the independence number is not
  formalized. The bound has the loss of one of the erratum above. In Example 3.11 the functions
  are those of the erratum above, and the bound is stated for $1 \le k \le n$.
- Vertex covers and independent sets are those of the core. A vertex of the
  conflict graph is a pair $i \lt j$ with a bit, the value of $x_i$. The degree bound of an
  instance $W$ counts the neighbours inside $W$.
:::

## Coverage

This entry covers Remark 3.6, the lower bounds of Examples 3.10 and 3.11, Corollary 4.4 in corrected
form, Definitions 2.2, 2.3 (for $k = 2$), 2.4, 5.1, 5.2, 6.3, 6.5, 6.7 and 6.9 with Example 6.10,
and Theorem 5.3, Corollaries 6.4, 6.6 and 6.8 and Theorem 6.11 as reductions. The framework is in
the core: Definitions 2.1, 2.5 and 2.8 (optimization problems and their LP and SDP formulations),
Definitions 3.1 to 3.3, Lemma 3.4 and Theorem 3.5 (the slack matrix, LP and SDP factorizations, the
affine form of Farkas' lemma and the factorization theorem), and Definition 4.1, Proposition 4.2 and
Remark 4.3 (affine reductions). The matching problem of Example 3.9 is the subject of the entry
[The matching polytope does not admit fully-polynomial size relaxation schemes](../matching-relaxation-schemes/index.md).
Not covered so far are Theorem 4.5, the hardness of MaxCUT and Max-$k$-XOR for linear programs,
which rests on Sherali–Adams integrality gaps, and Conjecture 4.6; the upper bound for juntas
in Example 3.11; the example on Hamiltonian cycles (Example 4.7); Max-MULTI-$k$-CUT
(Corollary 6.2), whose reduction
uses a gadget of Papadimitriou and Yannakakis; and the rounding of approximate slack matrices
(Section 7).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/AffineReductions/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/affine-reductions-lp-sdp.md
```
