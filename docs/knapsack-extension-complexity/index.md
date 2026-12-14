---
title: "The extension complexity of the knapsack polytope [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/knapsack-extension-complexity.md
```

:::{note}
This entry formalizes the results of the paper *A note on the extension complexity of the
knapsack polytope* by Sebastian Pokutta and Mathieu Van Vyve [@pokutta2013note]: the aggregation
of a system of equations into one knapsack equation (Observations 3.3 and 3.7), the face of a
knapsack polytope that is an extension of the correlation polytope (Theorem 3.5), and the lower
bounds for 0-1 knapsack polytopes (Corollary 3.6) and for unbounded knapsack polytopes (Corollary
3.8). Numbers refer to the preprint of February 2013 on Optimization Online.
:::

:::{admonition} Errata
:class: warning

**Corollaries 3.6 and 3.8.** Both are stated as
$\operatorname{xc}(P) \in \Omega(2^{\sqrt{n}})$ for a knapsack polytope
$P \subseteq \mathbb{R}^n$. The argument gives $2^{\Omega(\sqrt{n})}$. The knapsack polytope of
Theorem 3.5 lies in dimension $k = 18n^2$ and has a face that is an extension of
$\operatorname{COR}(n)$, so its extension complexity is at least that of
$\operatorname{COR}(n)$, which is $2^{\Omega(n)} = 2^{\Omega(\sqrt{k})}$. A bound of the form
$c \cdot 2^{\sqrt{k}}$ cannot be obtained in this way, because
$\operatorname{xc}(\operatorname{COR}(n)) \le 2^n = 2^{\sqrt{k/18}}$. The formal statements have
the explicit bound $(3/2)^{\lfloor \sqrt{N/2} \rfloor}$ for knapsack polytopes in dimension $N$.
:::

The 0-1 knapsack problem has a single linear constraint, a pseudo-polynomial algorithm and a
fully polynomial approximation scheme, and its polytope can be approximated within any factor
$1 + \varepsilon$ by a polytope with a polynomial number of inequalities
[@bienstock2008approximate]. The paper shows that the knapsack polytope itself is not small:
there are 0-1 knapsack polytopes and unbounded knapsack polytopes whose extension complexity is
exponential in the square root of the dimension. A similar result was found independently by
@avis2015extension.

The proof embeds the correlation polytope, whose extension complexity is at least $(3/2)^n$ by
the theorem of @fiorini2015exponential with the constant of @kaibel2015short; the polytope and
this bound are in the entry
[Extended formulations: the core](../extended-formulations-core/index.md).
A system of equations with 0/1 solutions describes the vertices $b b^\top$ of the correlation
polytope. The equations are added up with weights that have no integer relation, which gives one
knapsack equation with the same integer solutions. These solutions span a face of the knapsack
polytope, and the face projects onto the correlation polytope.

## Knapsack polytopes

```{prf:definition} The 0-1 knapsack polytope
:label: def-knapsack-extension-complexity-knapsack
:nonumber:

For weights $a \in \mathbb{R}^N$ and a capacity $b$, the 0-1 knapsack polytope is

$$
\operatorname{conv}\{x \in \{0, 1\}^N : a^\top x \le b\} .
$$
```

```{prf:definition} The unbounded knapsack polytope
:label: def-knapsack-extension-complexity-unbounded
:nonumber:

The unbounded knapsack polytope of $a$ and $b$ is

$$
\operatorname{conv}\{x \in \mathbb{Z}_{\ge 0}^N : a^\top x \le b\} .
$$
```

```{prf:proposition} The knapsack inequality
:label: prop-knapsack-extension-complexity-valid
:nonumber:

The inequality $a^\top x \le b$ is valid for both polytopes.
```

So the points of a knapsack polytope with $a^\top x = b$ form a face, and by the rule of the core
for faces of a convex hull this face is the convex hull of the integer points with
$a^\top x = b$.

## One equation instead of many

```{prf:observation} Weights without integer relations
:label: obs-knapsack-extension-complexity-weights
:enumerator: 3.3

For every $m$ there are positive real numbers $\lambda_1, \dots, \lambda_m$ such that
$\sum_c \lambda_c d_c = 0$ with integers $d_c$ implies $d_c = 0$ for all $c$.
```

The powers $s^0, \dots, s^{m-1}$ of a positive transcendental number $s$ have this property,
because an integer relation between them is a polynomial with integer coefficients that vanishes
at $s$. Here $s$ is the square of Liouville's number $\sum_i 2^{-i!}$, whose transcendence is in
Mathlib. The paper takes algebraically independent reals. If $\ell_c(x) = r_c$, $c = 1, \dots, m$,
are equations with integer coefficients, an integer vector $x$ satisfies
$\sum_c \lambda_c \ell_c(x) = \sum_c \lambda_c r_c$ exactly when it satisfies all $m$ equations:
this is Observation 3.3 of the paper for 0/1 vectors and Observation 3.7 for integer vectors.

The system for the correlation polytope has, for a set of $n$ elements, the variables $b_i$ and
$\bar b_i$ for every $i$ and the variables $z_{ij}$, $v_{ij}$ and $\bar v_{ij}$ for every pair
$i \lt j$, and the equations

$$
b_i + \bar b_i = 1, \qquad v_{ij} + \bar v_{ij} = 1, \qquad b_i + b_j + 2 z_{ij} + v_{ij} = 3 .
$$

In nonnegative integers, the first two families force $b_i$ and $v_{ij}$ to be $0$ or $1$. The
third then leaves one solution for every choice of $b_i$ and $b_j$: since $b_i + b_j + v_{ij}$
must be odd, $v_{ij} = 1$ exactly when $b_i = b_j$, and $z_{ij} = 1 - b_i b_j$. So the solutions
correspond to the vectors $b \in \{0, 1\}^n$, and all of them are 0/1 vectors. There are
$2n + 3\binom{n}{2} = (3n^2 + n)/2$ variables.

## The face

```{prf:theorem} A face of the knapsack polytope
:label: thm-knapsack-extension-complexity-face
:enumerator: 3.5

For every $n \ge 1$ there are positive weights $a$ and a positive capacity $b$ for
$N = (3n^2 + n)/2$ items and a linear map $\pi$ such that, for the 0-1 knapsack polytope $P$ and
for the unbounded knapsack polytope $P$ of $a$ and $b$,

$$
\pi\bigl(P \cap \{x : a^\top x = b\}\bigr) = \operatorname{COR}(n) .
$$
```

The weight of a variable is the sum of $\lambda_c$ times its coefficient over the equations $c$,
and $b = \sum_c \lambda_c r_c$. Every variable occurs in an equation, so the weights are
positive. The face is the convex hull of the integer points with $a^\top x = b$, and these are
the solutions of the system, in the 0-1 case and in the unbounded case alike. The map $\pi$ sends
$x$ to the matrix with the entries $b_i$ on the diagonal and $1 - z_{ij}$ off the diagonal,
written linearly as $b_i + \bar b_i - z_{ij}$; on a solution this is $b b^\top$.

## The lower bounds

```{prf:proposition} Adding items
:label: prop-knapsack-extension-complexity-mono
:nonumber:

Adding items with nonnegative weights does not decrease the extension complexity of a 0-1 or
unbounded knapsack polytope with nonnegative weights.
```

Restricting a feasible vector to the old items gives a feasible vector, and a feasible vector of
the old items extends by zero. So the smaller polytope is a coordinate projection of the larger
one.

```{prf:corollary} 0-1 knapsack polytopes
:label: cor-knapsack-extension-complexity-knapsack
:enumerator: 3.6

For every $N \ge 2$ there is a 0-1 knapsack polytope $P \subseteq \mathbb{R}^N$ with positive
weights and positive capacity such that

$$
\operatorname{xc}(P) \ge (3/2)^{\lfloor \sqrt{N/2} \rfloor} .
$$
```

```{prf:corollary} Unbounded knapsack polytopes
:label: cor-knapsack-extension-complexity-unbounded
:enumerator: 3.8

For every $N \ge 2$ there is an unbounded knapsack polytope $P \subseteq \mathbb{R}^N$ with
positive weights and positive capacity such that

$$
\operatorname{xc}(P) \ge (3/2)^{\lfloor \sqrt{N/2} \rfloor} .
$$
```

For $n = \lfloor \sqrt{N/2} \rfloor$ the system has $(3n^2 + n)/2 \le 2n^2 \le N$ variables. The
face of Theorem 3.5 and the monotonicity of the extension complexity under faces and projections
(Lemma 3.1 of the paper, Lemma 9 of the entry on exponential lower bounds) give a knapsack
polytope with $(3n^2 + n)/2$ items and extension complexity at least
$\operatorname{xc}(\operatorname{COR}(n)) \ge (3/2)^n$, and the remaining items are added with
weight $1$.

:::{admonition} Stronger than the paper
:class: tip

- **Corollaries 3.6 and 3.8.** The bound is explicit, $(3/2)^{\lfloor \sqrt{N/2} \rfloor}$ for
  knapsack polytopes in every dimension $N \ge 2$
  ([](#cor-knapsack-extension-complexity-knapsack),
  [](#cor-knapsack-extension-complexity-unbounded)). The construction of the paper needs
  $18 n^2$ variables for the correlation polytope $\operatorname{COR}(n)$, which gives the
  exponent $\sqrt{N/18}$; the equations used here need $(3n^2 + n)/2$ variables.
:::

:::{note}
**Differences from the paper.**
- The paper encodes the vertices of the correlation polytope by a 3SAT formula with four clauses
  for every ordered pair and turns the clauses into inequalities with slack variables, in
  $18n^2$ variables. Here the products are encoded directly by the equations above, in
  $(3n^2 + n)/2$ variables. The equations $b_i + \bar b_i = 1$ and $v_{ij} + \bar v_{ij} = 1$
  are needed only in the unbounded case.
- The weights are powers of one transcendental number. Only the absence of integer relations
  between the weights is used.
- The unbounded knapsack polytope is the convex hull of the feasible vectors of nonnegative
  integers.
:::

## Coverage

This entry covers Observations 3.3 and 3.7, Theorem 3.5 and Corollaries 3.6 and 3.8. Lemma 3.1
is Lemma 9 of the entry on exponential lower bounds, and Theorem 2.4 is its Theorem 7. Not
covered are the remarks on the minimization version of the knapsack polytope, on weights with
finite encoding length (Remark 3.4) and on relaxation schemes for the unbounded knapsack
problem.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/KnapsackXC/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/knapsack-extension-complexity.md
```
