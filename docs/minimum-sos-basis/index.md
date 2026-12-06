---
title: Finding a smallest monomial basis for a sum-of-squares polynomial is NP-hard
numbering:
  headings: false
---

```{include} ../_generated/provenance/minimum-sos-basis.md
```

A sum-of-squares (SOS) polynomial $p$ can have many decompositions
$p=\sum_i h_i^2$. Among all such decompositions over the reals, how few
distinct monomials can appear in the polynomials $h_i$?

In *Neural Sum-of-Squares*, @pelleriti2025neuralsos left open the computational
complexity of finding a smallest such basis (Section 1, footnote 1). We prove
that even deciding whether $t$ monomials suffice is NP-hard for homogeneous
quartics supplied with a rational SOS decomposition.

For a polynomial of degree at most four, let $z$ list all monomials of degree
at most two. Every SOS decomposition gives a positive semidefinite Gram matrix
$Q$ with $p=z^\top Qz$. If $C$ contains the coefficients of the summands, then
$Q=C^\top C$, so $Q_{aa}=\sum_i C_{ia}^2$. A diagonal entry is positive
exactly when the corresponding monomial appears in some $h_i$. The smallest
basis size is therefore the fewest positive diagonal entries in any positive
semidefinite Gram matrix for $p$.

## The minimum basis problem

```{prf:definition} A sum-of-squares basis
:label: def-minimum-sos-basis-global

A polynomial $p\in\mathbb R[x_1,\ldots,x_n]$ has an SOS monomial basis of size
at most $t$ if there exist a set $S$ of at most $t$ monomials and real
polynomials $h_1,\ldots,h_r$ such that

$$
p=\sum_{i=1}^r h_i^2,\qquad \operatorname{supp}(h_i)\subseteq S
\quad\text{for every }i.
$$

Write $b(p)$ for the least such size, and take $b(p)=\infty$ when there is no
SOS decomposition. A monomial shared by several summands counts once.
```

The input represents $p$ by listing its terms. The [input encoding](#sec-minimum-sos-basis-encoding)
specifies the length in bits used to measure running time.

```{prf:theorem} NP-hardness of finding a smallest SOS basis
:label: thm-minimum-sos-basis

Given a polynomial $p\in\mathbb Q[x_1,\ldots,x_n]$ of total degree at most four
and a threshold $t\in\mathbb N$, deciding whether $b(p)\leq t$ is NP-hard
under polynomial-time many-one reductions.
```

Every output of the reduction comes with an SOS decomposition. An algorithm
that returns a smallest basis on these inputs would decide the threshold
problem by counting the monomials in its output.

## Graph quartics

For a finite simple graph $G=(V,E)$ on $n$ vertices, put
$$
p_G(x)=\sum_{i\in V}x_i^4+2\sum_{\{i,j\}\in E}x_i^2x_j^2.
$$ (eq-minimum-sos-basis-polynomial)

```{prf:proposition} A sum of squares for every graph
:label: prop-minimum-sos-basis-sos

The polynomial $p_G$ is a sum of squares.
```

Each vertex contributes the square $(x_i^2)^2$. Each edge contributes two
copies of $(x_i x_j)^2$. This gives a decomposition over the integers for
every graph, independently of the threshold.

```{prf:theorem} The global basis size of a graph quartic
:label: thm-minimum-sos-basis-global-identity

Let $\operatorname{cd}(G)$ be the smallest number of edges whose deletion
leaves a disjoint union of cliques. For every $t\in\mathbb N$,
$$
b(p_G)\leq t\quad\Longleftrightarrow\quad n+\operatorname{cd}(G)\leq t.
$$
In particular, $b(p_G)=n+\operatorname{cd}(G)$.
```

The path $1$–$2$–$3$ is connected and is missing the edge $\{1,3\}$.
Deleting either edge leaves two cliques, so its quartic needs exactly
$3+1=4$ monomials. The vertex and edge squares above use five. The following
decomposition attains four because the cross term in $(x_1^2+x_2^2)^2$
accounts for the edge $\{1,2\}$ without using $x_1x_2$ in a summand.
$$
p_G=(x_1^2+x_2^2)^2+(x_3^2)^2+(x_2x_3)^2+(x_2x_3)^2.
$$

```{prf:theorem} Hardness on graph quartics
:label: thm-minimum-sos-basis-global-restricted

The language of inputs $(p,t)$ for which $p=p_G$ for some finite simple
graph $G$ and $b(p)\leq t$ is NP-hard.
```

```{prf:theorem} An explicit rational decomposition on every output
:label: thm-minimum-sos-basis-explicit

Every language $L$ in NP admits a polynomial-time reduction that, on each word
$w$, produces a homogeneous graph quartic of degree four and a threshold $t$
with $w\in L$ if and only if $b(p_G)\leq t$. Every nonzero coefficient of
$p_G$ belongs to $\{1,2\}$. The output records also encode a rational SOS
decomposition of $p_G$, on both yes- and no-instances.
```

## From monomials to a Gram matrix

Let $B_n$ be the set of all monomials of degree at most two in $n$ variables,
including $1$, and let $z$ list them in a fixed order.

```{prf:definition} The Gram support decision problem
:label: def-minimum-sos-basis-language

An input $(p,t)$ is accepted if there is a real positive semidefinite
matrix $Q$ indexed by $B_n$ with $p=z^\top Qz$ and at most $t$ nonzero
diagonal entries. Write $\operatorname{dsupp}(Q)=\{a:Q_{aa}\ne0\}$.
```

```{prf:theorem} Gram support characterizes the global basis bound
:label: thm-minimum-sos-basis-equivalence

For every real polynomial $p$ of degree at most four and every threshold $t$,
$b(p)\leq t$ if and only if there is a positive semidefinite Gram matrix $Q$
for $p$ on $B_n$ with $|\operatorname{dsupp}(Q)|\leq t$.
```

```{prf:proof} of [](#thm-minimum-sos-basis-equivalence)
:nonumber:

Suppose that some summand $h_i$ is nonzero. Let $a$ be the greatest exponent
among all summands in graded lexicographic order. The coefficient of $x^{2a}$
in $p$ is $\sum_i ([x^a]h_i)^2>0$. Indeed, two exponents at most $a$ in
this order can sum to $2a$ only when both equal $a$. Hence $2|a|\leq4$,
and every summand has degree at most two. The same coefficient argument
rules out a nonzero summand in a decomposition of zero.

Put the coefficient vectors of the $h_i$ in the rows of $C$. Then $Q=C^\top C$
represents $p$, and $Q_{aa}=\sum_i C_{ia}^2$ is nonzero exactly when a
summand uses the corresponding monomial. Conversely, factor any feasible
$Q$ as $C^\top C$ over the reals. The entries of $Cz$ give a decomposition
on precisely those monomials.
```

```{prf:theorem} Minimum Gram support of a graph quartic
:label: thm-minimum-sos-basis-gram-identity

Among all positive semidefinite Gram matrices for $p_G$ on $B_n$, the minimum
diagonal support size is $n+\operatorname{cd}(G)$.
```

```{prf:proof} of [](#thm-minimum-sos-basis-gram-identity) and [](#thm-minimum-sos-basis-global-identity)
:nonumber:

Write $s_i=x_i^2$ and $m_{ij}=x_ix_j$. In any Gram representation of $p_G$,
comparison of the coefficients of $x_i^4$ and $x_i^2x_j^2$ gives
$$
 Q_{s_i,s_i}=1,\qquad
 2Q_{s_i,s_j}+Q_{m_{ij},m_{ij}}=2\,\mathbf{1}_{\{i,j\}\in E}
 \quad(i\ne j).
$$

Group vertices with identical Gram columns at $s_i$. If $i,j$ are distinct
vertices of one block, then $Q_{s_i,s_j}=1$. The mixed diagonal is
nonnegative, so the coefficient equation forces $\{i,j\}\in E$. Each block
is therefore a clique. If an edge crosses between blocks and its mixed
diagonal were zero, the equation would again give $Q_{s_i,s_j}=1$.
In a factorization $Q=C^\top C$ the two corresponding columns of $C$ are
unit vectors with inner product one, hence equal. Their Gram columns would
be equal as well. Thus every crossing edge uses an additional diagonal
coordinate. Deleting the crossing edges leaves a disjoint union of cliques,
giving the lower bound $n+\operatorname{cd}(G)$.

Conversely, an optimal deletion leaves clique blocks $D$. For each block take
one square $(\sum_{i\in D}x_i^2)^2$. For each crossing edge take two copies
of $(x_ix_j)^2$. These squares sum to $p_G$ and together use one monomial per
vertex and one per crossing edge. Their Gram matrix attains the lower bound.
[](#thm-minimum-sos-basis-equivalence) gives the same optimum over all SOS
decompositions.
```

## The polynomial-time reduction

```{prf:theorem} NP-hardness of Gram support
:label: thm-minimum-sos-basis-gram

The Gram support decision problem is NP-hard under polynomial-time many-one
reductions on binary words.
```

```{prf:theorem} Gram support on graph quartics
:label: thm-minimum-sos-basis-gram-restricted

The Gram support problem remains NP-hard when $p$ is restricted to graph quartics.
```

```{prf:proof} of [](#thm-minimum-sos-basis-gram) and [](#thm-minimum-sos-basis-gram-restricted)
:nonumber:

The graph identity takes a Cluster Deletion instance $(G,k)$ to the polynomial
$p_G$ with threshold $|V|+k$. Cluster Deletion is NP-hard [@shamir2004cluster].
The Lean proof also constructs the reduction to Cluster Deletion, starting
from a polynomial-time verifier for an arbitrary language in NP.

On input $w$, the Cook–Levin construction produces clauses that are satisfiable
exactly when the verifier accepts $w$ with some certificate. Fill unused clause
slots with the unit clause $(y)$ on a fresh variable and add one more copy.
Any satisfying assignment extends by setting $y$ true. Build a graph $H$ on
literal positions. Join two occupied positions when they belong to different
clauses and their literals can both be true. With $k\geq2$ clause
slots, a $k$-clique chooses one consistent literal per clause. Such a choice
exists exactly when the clauses are satisfiable. Unused literal positions
are isolated.

If $H$ has $m$ vertices, adjoin a clique of $M=m^2+1$ new vertices adjacent
to every vertex of $H$. Use the deletion budget $K=M(m-k)+m^2$. A clique of
size at least $k$ in $H$ can share a block with all new vertices. Make each
remaining vertex a singleton. At most $M(m-k)$ edges from new to original
vertices cross blocks, and at most $m^2$ edges of $H$ cross, giving the budget
$K$. If every clique of $H$ has size at most $k-1$, each
new vertex has at least $m-k+1$ edges to original vertices outside its block.
Together these require at least $M(m-k+1)>K$ deletions.

The new graph $G$ has $N=m+M$ vertices. The reduction emits its quartic with
threshold $N+K$. There are at most $N^2$ term records, the variable indices
are below $N$, and $N+K=O(m^3)$. Clause generation, adjacency tests and
writing the records all take polynomial time in the binary input length on
the formalization's single-tape Turing-machine model.
```

```{prf:proof} of [](#thm-minimum-sos-basis), [](#thm-minimum-sos-basis-global-restricted) and [](#thm-minimum-sos-basis-explicit)
:nonumber:

Use the same reduction. [](#thm-minimum-sos-basis-equivalence) preserves
the answer at every threshold. Each output record for $x_i^2x_j^2$ also
specifies the square summand $x_ix_j$, including $x_i^2$ when $i=j$.
The two orientations of an edge contribute two copies of its square.
```

(sec-minimum-sos-basis-encoding)=
## Input encoding

The Lean language uses binary words. A natural number $a$ is written as
$1^a0$, a field $(a,b)$ as the bit $b$ followed by this code, and a list
as its length followed by its elements. The first record contains the
variable count $n$ and threshold $t$, each with its sign bit set. Every
subsequent record consists of a signed nonzero numerator, a positive
denominator, and at most four variable indices from $0$ to $n-1$. The
numerator's sign bit is $1$ for positive and $0$ for negative. The denominator
and indices have sign bit $1$. Index $j$ denotes $x_{j+1}$, and repeated
indices give powers. Records with the same monomial are added. The empty
term list represents zero, and malformed words are rejected.

The [attribution notice](NOTICE.txt) records the source revision of the
Cook–Levin construction and its Turing-machine compiler. These modules retain
their [Apache license](LICENSE.txt).

## Formal statements

```{literalinclude} ../../lean/Lemmata/MinimumSOSBasis/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/minimum-sos-basis.md
```
