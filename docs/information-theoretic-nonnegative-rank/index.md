---
title: "Information-theoretic approximations of the nonnegative rank [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/information-theoretic-nonnegative-rank.md
```

:::{note}
This entry formalizes results of the paper *Information-theoretic approximations of the
nonnegative rank* by Gábor Braun, Rahul Jain, Troy Lee and Sebastian Pokutta
[@braun2017information]: the relation between external and internal information (Lemma 3.3),
the additivity of common information under tensoring (Lemma 5.5), the lower bound of the dual
characterization (Proposition 5.2), the common information $\frac{2}{3} n$ bits of the
disjointness matrix (Lemma 3.2 with Example 5.3), and the lower bound $n \ln (3/2)$ on the
common information of the unique disjointness matrix given disjointness (Lemma 6.1 and Theorem
6.2). Numbers refer to revision 3 of the full version, ECCC report TR13-158.
:::

The common information of a nonnegative matrix $M$ is the least information
$I[A, B; \Pi]$ that a seed $\Pi$ has about the random row $A$ and the random column $B$ of $M$,
where a seed is a random variable given which $A$ and $B$ are independent
[@wyner1975common]. Nonnegative factorizations are seeds, so the common information is at most
the logarithm of the nonnegative rank [@braun2013common]. The definitions and this bound are in
the entry [Extended formulations: the core](../extended-formulations-core/index.md), where
$C[M]$ is the common information, $C[M \mid \omega]$ the common information given a condition,
and entropies are in nats.

The paper studies common information as a quantity of its own. It shows that common information
is additive under tensor products, that it is the logarithm of the nonnegative rank in an
amortized sense, and it develops the dual characterization of @witsenhausen1976values into a
tool for explicit lower bounds. This entry covers the additivity, the lower bound of the dual
characterization with the disjointness matrix as an example, and a bound for unique
disjointness. The last bound uses the counting lemma of Kaibel and Weltge [@kaibel2015short] and
shows that the event "row and column are disjoint" is a better condition for unique
disjointness than the coins of the entry
[Common information and unique disjointness](../common-information-unique-disjointness/index.md):
it gives the constant $\ln (3/2) \approx 0.405$ in place of $\ln 2 / 8 \approx 0.087$.

## External and internal information

In communication complexity the information $I[A, B; \Pi]$ that a protocol reveals to an
observer is its external information cost, and $I[A; \Pi \mid B] + I[B; \Pi \mid A]$, what the
two parties learn about each other's input, is its internal information cost. For seeds the two
differ by a constant.

```{prf:lemma} External and internal information
:label: lem-information-theoretic-nonnegative-rank-external-internal
:enumerator: 3.3

Let $A$, $B$ and $\Pi$ be random variables with finitely many values such that $A$ and $B$ are
independent given $\Pi$. Then

$$
I[A, B; \Pi] = I[A; \Pi \mid B] + I[B; \Pi \mid A] + I[A; B] .
$$
```

Written in entropies, the right side minus the left side is
$H[A, \Pi] + H[B, \Pi] - H[A, B, \Pi] - H[\Pi] = I[A; B \mid \Pi]$, which vanishes. The seed of
a nonnegative factorization has this property by the core.

## Tensoring

The Kronecker product $M \otimes N$ has the rows $(a, a')$ and the columns $(b, b')$, and the
entries $M_{ab} N_{a'b'}$. Its induced distribution is the product of the induced distributions
of $M$ and $N$.

```{prf:lemma} Common information and tensoring
:label: lem-information-theoretic-nonnegative-rank-kronecker
:enumerator: 5.5

For nonnegative matrices $M$ and $N$ that are not zero,

$$
C[M \otimes N] = C[M] + C[N] .
$$
```

*At most.* If $M = TU$ and $N = T'U'$ are nonnegative factorizations, then
$(T \otimes T')(U \otimes U')$ is a nonnegative factorization of $M \otimes N$, and its seed
distribution is the product of the two seed distributions. On a product of two probability
spaces the entropy of a pair of random variables that live on different factors is the sum of
the entropies, so the information of the product seed is the sum of the informations of the two
seeds.

*At least.* Let $M \otimes N = TU$ be a nonnegative factorization with seed $\Pi$. The pairs
$(A, B)$ and $(A', B')$ of the two blocks of the row and the column are independent, so by the
direct sum property of the core

$$
I[A, A', B, B'; \Pi] \ge I[A, B; \Pi] + I[A', B'; \Pi] .
$$

Adding up the rows of $T$ and the columns of $U$ over the second coordinates gives a nonnegative
factorization of a multiple of $M$ with the same seed: under the seed distribution of $(T, U)$
the triple $(A, B, \Pi)$ has the law that it has under the seed distribution of the new
factorization. So $I[A, B; \Pi] \ge C[M]$, and in the same way $I[A', B'; \Pi] \ge C[N]$.

The hypothesis that the matrices are not zero is needed with the conventions of the core, where
the zero matrix has common information $0$: for $N = 0$ the left side is $0$ and the right side
is $C[M]$.

```{prf:definition} Tensor powers
:label: def-information-theoretic-nonnegative-rank-tensor-power
:nonumber:

The $n$-th tensor power $M^{\otimes n}$ of a matrix $M$ has the $n$-tuples of rows and of
columns of $M$ as its rows and columns, and the entries $\prod_i M_{a_i b_i}$.
```

```{prf:lemma} Common information of tensor powers
:label: lem-information-theoretic-nonnegative-rank-tensor-power
:enumerator: 5.5

For a nonnegative matrix $M$ that is not zero and every $n$,

$$
C[M^{\otimes n}] = n\, C[M] .
$$
```

After renaming rows and columns, $M^{\otimes (n + 1)}$ is $M \otimes M^{\otimes n}$, and the
common information does not depend on the names of the rows and columns.

## The dual bound

A nonnegative factorization writes $M$ as a sum $\sum_k x_k y_k^\top$ of rank-one matrices with
nonnegative vectors $x_k$ and $y_k$. The information of its seed is the entropy of $M$ minus the
average entropy of the rank-one terms. The entropy mass and this formula are used by another
entry too, so they are defined and proved in the
[core](../extended-formulations-core/index.md#prop-extended-formulations-core-seed-info-formula);
they are stated here again because the dual bound is derived from them.

```{prf:definition} Entropy mass
:label: def-information-theoretic-nonnegative-rank-entropy-mass
:nonumber:

For a nonnegative vector $x$ with sum $s$, let

$$
G(x) = -\sum_i x_i \ln x_i + s \ln s .
$$

For $s > 0$ this is $s$ times the entropy of the distribution $x / s$.
```

```{prf:proposition} The information of a seed
:label: prop-information-theoretic-nonnegative-rank-seed-formula
:nonumber:

Let $M = \sum_k x_k y_k^\top$ be a nonnegative factorization of a matrix that is not zero. Let
$t_k$ and $u_k$ be the sums of the entries of $x_k$ and $y_k$, and $w$ the sum of the entries of
$M$. Then the seed $\Pi$ of the factorization satisfies

$$
I[A, B; \Pi] = H[M] - \frac{1}{w} \sum_k \bigl(u_k\, G(x_k) + t_k\, G(y_k)\bigr),
$$

where $H[M]$ is the entropy of the induced distribution of $M$.
```

The seed takes the value $k$ with probability $t_k u_k / w$, and given $\Pi = k$ the row and the
column are independent with the distributions $x_k / t_k$ and $y_k / u_k$. So the subtracted
term is $H[A, B \mid \Pi]$. Its supremum over all seeds is the private information of
Definition 2.5 of the paper.

```{prf:proposition} The dual bound
:label: prop-information-theoretic-nonnegative-rank-dual-bound
:enumerator: 5.2

Let $M$ be a nonnegative matrix that is not zero, with sum of entries $w$. Let $L$ be a real
matrix of the same format and $\beta$ a number such that

$$
H[p] + H[q] - \langle L, p q^\top \rangle \le \beta
$$

for all distributions $p$ on the rows and $q$ on the columns. Then

$$
C[M] \ge H[M] - \beta - \frac{\langle L, M \rangle}{w} .
$$
```

By the previous proposition and the hypothesis for $p = x_k / t_k$ and $q = y_k / u_k$,

$$
u_k\, G(x_k) + t_k\, G(y_k) = t_k u_k \bigl(H[p] + H[q]\bigr)
  \le \beta\, t_k u_k + \langle L, x_k y_k^\top \rangle,
$$

and the right sides add up to $\beta w + \langle L, M \rangle$. This is the inequality (3) of
Proposition 5.2 for full matrices; $L$ is the transpose of the matrix $\Lambda$ of the paper.
That the bound is tight for a suitable sequence of matrices $L$ is a theorem of
@witsenhausen1976values and is not formalized.

## The disjointness matrix

```{prf:definition} The disjointness matrix
:label: def-information-theoretic-nonnegative-rank-disjointness
:nonumber:

The rows and columns of the disjointness matrix $\mathrm{DISJ}_n$ are the subsets of $[n]$, and
its entry at $(a, b)$ is $1$ if $a \cap b = \emptyset$ and $0$ otherwise.
```

```{prf:theorem} Common information of the disjointness matrix
:label: thm-information-theoretic-nonnegative-rank-disjointness
:enumerator: 3.2

$$
C[\mathrm{DISJ}_n] = \frac{2 \ln 2}{3}\, n,
$$

which is $\frac{2}{3} n$ bits.
```

For $n = 1$ the matrix is $\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$,
and its common information of $2/3$ bits is Theorem 7 of @witsenhausen1976values. Here both
bounds are proved. The upper bound is the factorization

$$
\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}
  = \begin{pmatrix} 1/2 & 1 \\ 0 & 0 \end{pmatrix}
  + \begin{pmatrix} 1/2 & 0 \\ 1 & 0 \end{pmatrix},
$$

whose seed has the information $\ln 3 - h(1/3) = \frac{2}{3} \ln 2$ by the formula above, where
$h$ is the entropy of a coin. The lower bound is the dual bound for the matrices
$L = \operatorname{diag}(\ln 2, c)$ of Example 5.3 of the paper. For every
$\varepsilon > 0$ there is a number $c$ with

$$
h(x) + h(y) - \ln 2 \cdot x y - c\, (1 - x)(1 - y) \le h(1/3) + \varepsilon - \tfrac{1}{3} \ln 2
$$

for all $x, y \in [0, 1]$: if $x$ and $y$ are at most $1 - \delta$, the term with $c$ is large;
if for instance $y \ge 1 - \delta$, then $h(y) \le h(\delta)$ is small and $h(x)$ lies below its
tangent at $1/3$, which has slope $\ln 2$. The disjointness matrix of $[n]$ is the $n$-th tensor
power of the one for $n = 1$ after renaming the rows and columns, so the lemma on tensor powers
gives the general case, the second statement of Lemma 3.2 of the paper.

## Unique disjointness given disjointness

Let the rows and columns be the subsets of $[n]$. A rank-one term of a nonnegative completion of
the unique disjointness matrix is positive on a rectangle that contains no pair with exactly one
common element. The counting lemma of Kaibel and Weltge, which is in the entry
[Extended formulations: the core](../extended-formulations-core/index.md),
bounds the number of disjoint pairs in such a rectangle by $2^n$.

```{prf:lemma} Recoding disjoint sets
:label: lem-information-theoretic-nonnegative-rank-recoding
:enumerator: 6.1

Let $A$ and $B$ be independent random subsets of $[n]$ with $P[|A \cap B| = 1] = 0$. Then at
most $2^n$ disjoint pairs $(a, b)$ have positive probability, and

$$
H[A, B \mid A \cap B = \emptyset] \le n \ln 2 .
$$
```

The paper proves the first statement by an explicit code of $n$ bits for the pairs; here it is
the counting lemma. The second follows because a distribution on at most $2^n$ points has
entropy at most $n \ln 2$. In the formal statement the independent sets are given by two
nonnegative weight functions $p$ and $q$ with $p(a)\, q(b) = 0$ whenever $|a \cap b| = 1$,
which need not be normalized.

```{prf:definition} The condition of disjointness
:label: def-information-theoretic-nonnegative-rank-disjoint-condition
:nonumber:

The condition of disjointness is the event $A \cap B = \emptyset$: it has one value, with weight
$1$ at the disjoint pairs $(a, b)$ and $0$ at the others.
```

```{prf:theorem} Common information of unique disjointness given disjointness
:label: thm-information-theoretic-nonnegative-rank-disjoint
:enumerator: 6.2

Let $M$ be a nonnegative matrix whose rows and columns are the subsets of $[n]$, with
$M_{ab} = 1$ if $a \cap b = \emptyset$ and $M_{ab} = 0$ if $|a \cap b| = 1$. Then

$$
C[M \mid A \cap B = \emptyset] \ge n \ln \frac{3}{2} .
$$
```

Let $\Pi$ be the seed of a nonnegative factorization $M = TU$. Given the event, the pair
$(A, B)$ is uniform on the $3^n$ disjoint pairs, so $H[A, B \mid A \cap B = \emptyset] = n \ln 3$.
Given also $\Pi = k$, the pair is distributed on the disjoint pairs in proportion to
$T_{ak} U_{kb}$, and $T_{ak} U_{kb} = 0$ when $|a \cap b| = 1$ because $M_{ab} = 0$ there. By
the previous lemma this distribution has entropy at most $n \ln 2$. Hence

$$
I[A, B; \Pi \mid A \cap B = \emptyset] \ge n \ln 3 - n \ln 2 .
$$

In the paper the theorem is stated for the partial matrix, whose common information is the
infimum over all completions $M$ of the common information given that the entry is defined.
Since the pairs with one common element have probability zero, this is the infimum of the
quantity above.

```{prf:corollary} Nonnegative rank of the completions of unique disjointness
:label: cor-information-theoretic-nonnegative-rank-completion
:nonumber:

Every nonnegative matrix on the subsets of $[n]$ with entries $1$ at the disjoint pairs and $0$
at the pairs with exactly one common element has nonnegative rank at least $(3/2)^n$.
```

This is the bound of Kaibel and Weltge, obtained through common information: the common
information given any condition is at most the logarithm of the nonnegative rank.

:::{note}
**Differences from the paper.**
- Entropies are in nats; the paper uses bits, so its bound $n \log_2 (3/2)$ reads
  $n \ln (3/2)$ here.
- Seeds have finitely many values, as in the core: the common information is an infimum over
  nonnegative factorizations with finitely many terms.
- Lemma 3.3 is stated for arbitrary random variables $A$, $B$, $\Pi$ with $A$ and $B$
  independent given $\Pi$.
- Lemma 5.5 assumes that the matrices are not zero. The paper considers matrices through their
  induced distributions, which do not exist for the zero matrix.
- Lemma 6.1 is proved with the counting lemma of Kaibel and Weltge instead of the code of the
  paper, and for weights that need not be normalized.
- Theorem 6.2 is stated for every completion of the partial matrix, with the event of
  disjointness as the condition. Partial matrices and their common information (Definition 5.1)
  are not formalized as notions.
- Proposition 5.2 is formalized for full matrices and as an inequality. The equality, and with it
  the continuity of common information (Lemma 5.7), rests on the theorem of Witsenhausen and is
  not covered.
- The value of the common information of the disjointness matrix of one element is proved here
  instead of being quoted. The paper's Example 5.3 also shows that no single matrix $L$ attains
  the bound; this is not formalized.
:::

## Coverage

This entry covers Lemma 3.3, Lemma 5.5, the inequality of Proposition 5.2 for full matrices, the
second statement of Lemma 3.2 with the bound of Example 5.3, Lemma 6.1 and Theorem 6.2. The
definitions of Section 2 and Fact 2.6 (1) and (3) are in the core. Not covered so far are the
comparison with the rectangle covering bound (Lemma 3.1) and the first statement of Lemma 3.2,
the characterization of common information as the amortized logarithm of the nonnegative rank
(Theorem 4.1 and Corollary 4.2), the equality in Proposition 5.2 and partial matrices, Example
5.4, Proposition 5.6, Lemma 5.7 and the second example of Section 5.3, and the bounds for
perturbed matrices of Sections 6.1 to 6.3.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/InfoNonnegRank/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/information-theoretic-nonnegative-rank.md
```
