---
title: Growth and prescribed endpoints for sets with distinct subset means
---

```{include} ../_generated/provenance/distinct-subset-means.md
```

For $n\ge 1$, let $a(n)$ be the least possible largest element of a set of
$n$ positive integers in which every two distinct nonempty subsets have
different arithmetic means. Javier Múgica asked for the upper limit of
$a(n)^{1/n}$ in [OEIS A259544](https://oeis.org/A259544).
Robert Israel observed there that the $\binom{n}{\lfloor n/2\rfloor}$
subsets in the middle layer have different sums, giving a lower limit
of at least $2$. A [separate proof by block composition](https://github.com/science-prince/ai-math-research-2026/blob/a6bcbba55cf3d670d0598b14607ba1d1b4d32669/research/left-to-solve/oeis-a259544/20261223-root-limit/PROOF.md)
establishes convergence to a value in $[2,4]$. We determine that value
by constructing sets with $a(n)\le 2^{n+o(n)}$. We also prove a uniform
bound for prescribing both the least and greatest elements of such a set.

## A square array

A binary expansion identifies a subset from its sum. A mean, however,
does not specify the size of the subset. To recover this information,
we store a short list of column counts alongside several binary expansions.

```{prf:theorem} Upper bound
:label: thm-distinct-subset-means-upper

For every integer $d\ge 1$,
$$
a(d^2)\le 2^{d^2}(d+1)^{5d}.
$$
```

```{prf:proof} of [](#thm-distinct-subset-means-upper)
:nonumber:
Index the rows and columns of a square array by $0,\ldots,d-1$. Put
$$
Q=(d+1)^3,\qquad L=(d+1)^2 2^d,\qquad K=Q^d
$$
and label cell $(i,j)$ by
$$
w_{ij}= Q^j+ K L^i 2^j.
$$
Since $Q^j<K$ and $L^i2^j<L^d$, each label lies strictly between
$0$ and $K L^d=2^{d^2}(d+1)^{5d}$.

Suppose two nonempty sets of cells $U,V$ have the same mean. Write
$g=\gcd(|U|,|V|)$, $p=|V|/g$ and $q=|U|/g$.
For their indicator arrays $u,v$ we have
$p\sum_{i,j} w_{ij}u_{ij}=q\sum_{i,j} w_{ij}v_{ij}$.
Each scaled column count is at most $d^3<Q$. Thus the lowest $d$
digits in base $Q$ give
$$
p\sum_i u_{ij}=q\sum_i v_{ij}\qquad (0\le j<d).
$$
Subtract this common part and divide by $K$. Each scaled row value
is less than $d^2 2^d<L$, so the digits in base $L$ give
$$
p\sum_j 2^j u_{ij}=q\sum_j 2^j v_{ij}\qquad (0\le i<d).
$$

Let $j$ be the first column meeting $U\cup V$. Divide the row equations
by $2^j$ and reduce modulo $2$. If $p$ is even, $q$ is odd, so every
$v_{ij}$ in this column is zero. Its column equation then forces every
$u_{ij}$ to be zero as well, a contradiction. Interchanging $U,V$
excludes even $q$. With both multipliers odd, the same parity test gives
$u_{ij}=v_{ij}$ throughout this column. The common positive column count
forces $p=q$. Uniqueness of binary expansion in each row gives $U=V$.
Taking singletons also proves that the $d^2$ labels are distinct.
```

## An estimate from even subsets

```{prf:theorem} Lower bound
:label: thm-distinct-subset-means-lower

For every integer $n\ge 2$,
$$
2(n-1)(4^{n-1}-1)\le 3n^2(a(n)-1)^2.
$$
```

```{prf:proof} of [](#thm-distinct-subset-means-lower)
:nonumber:
Arrange the $n$ labels of any eligible set in $[1,M]$ in an arbitrary
order. For each of the $R=2^{n-1}$ subsets $B$ of positions of even
size, including the empty set, let $S_B$ be the sum of the labels in
the first half of $B$ minus the sum in the second half.

These $R$ integers are distinct. Indeed, each coefficient vector has
all its $+1$ entries before all its $-1$ entries. The difference of
two such vectors cannot contain both $2$ and $-2$, since those two
positions would have to occur in opposite orders. Choosing the sign of
the difference, we obtain a vector $c$ with entries in $\{-2,-1,0,1\}$.
Let $U$ be the positions where $c$ is negative and $V$ the positions
where $|c|=1$. Then $c=\mathbf{1}_V-2\mathbf{1}_U$. The coefficients sum
to zero. If the two values of $S_B$ coincide, their weighted difference
also vanishes, so $|V|=2|U|$ and the label sum on $V$ is twice that
on $U$. Nonempty $U$ would give different subsets with the same mean.
Hence $U=V=\varnothing$, and the original vectors and supports coincide.

Any $R$ distinct integers have sum of squares at least $(R^3-R)/12$.
For $R\le1$ this is immediate. For larger $R$, remove the two extremes.
Their difference is at least $R-1$, so their squares sum to at least
$(R-1)^2/2$. Induction on the remaining $R-2$ integers gives the claim.

Now permute the labels uniformly at random. Pair each positive position
of $B$ with a different negative position. The mixed terms of $S_B^2$
have expectation zero by swapping the two labels in one of the pairs.
For a pair $X,Y$ drawn without replacement, write $\mu$ for the population
mean and $\sigma^2$ for the population variance. Summing over ordered
pairs and using $(X-1)(M-X)\ge0$ gives
$$
\mathbb E (X-Y)^2=\frac{2n}{n-1}\sigma^2,\qquad
\sigma^2\le(\mu-1)(M-\mu)\le\frac{(M-1)^2}{4}.
$$
Each position belongs to $R/2$ even subsets, giving $nR/4$ pairs in
total. We conclude that
$$
\frac{R^3-R}{12}\le\sum_B\mathbb E S_B^2
  \le \frac{Rn^2(M-1)^2}{8(n-1)}.
$$
Taking $M=a(n)$ and cancelling $R$ gives the bound.
```

## The growth rate

```{prf:theorem} Exact limit
:label: thm-distinct-subset-means

$$
\lim_{n\to\infty} a(n)^{1/n}=2.
$$
```

```{prf:proof} of [](#thm-distinct-subset-means)
:nonumber:
By [](#thm-distinct-subset-means-lower), $a(n)$ is bounded below by
a positive constant times $2^n/\sqrt n$. The distinctness property
passes to subsets. Taking $d=\lceil\sqrt n\rceil$ in
[](#thm-distinct-subset-means-upper) therefore gives
$$
\log a(n)\le d^2\log 2+5d\log(d+1)
             =n\log 2+O(\sqrt n\log n).
$$
Dividing the logarithmic bounds by $n$ and exponentiating proves the limit.
```

These estimates leave two other questions in A259544 unanswered.
Is $n=4$ the sole exception to $a(n)\ge 2^{n-1}$?
Does $a(n)/2^n$ tend to infinity?

## Prescribing both endpoints

For $n\ge 2$ let $T(n)$ be the least threshold such that every integer
$M\ge T(n)$ occurs as the maximum of an eligible set of size $n$ with
minimum $1$. This follows the fixed-minimum convention in the comments
and examples of [OEIS A259545](https://oeis.org/A259545). If we allowed
arbitrary minima, translation would give the threshold $a(n)$.

The [block-composition argument, Section 4](https://github.com/science-prince/ai-math-research-2026/blob/a6bcbba55cf3d670d0598b14607ba1d1b4d32669/research/left-to-solve/oeis-a259544/20261223-root-limit/PROOF.md)
gives $T(n)\le\lfloor n^2/4\rfloor(a(n-1)-1)+2$.
Together with [](#thm-distinct-subset-means) and $a(n)\le T(n)$,
this implies $T(n)^{1/n}\to2$. To get the strict bound in A259545
at every size, we count collisions with both endpoints fixed.

```{prf:theorem} Prescribed endpoints
:label: thm-distinct-subset-means-endpoints

Let $n\ge2$ and $M\ge4^{n-1}-1$ be integers. There is an eligible
$n$-element subset of $[1,M]$ containing $1$ and $M$. In particular,
$T(n)\lt 4^{n-1}$.
```

```{prf:proof} of [](#thm-distinct-subset-means-endpoints)
:nonumber:

Suppose first that $n\ge13$. Fix the labels $1$ and $M$ at two positions.
Choose the remaining $n-2$ labels independently and uniformly from
$2,\ldots,t+1$, with $t=4^{n-1}-4$ even. We have $t+1\lt M$.

Two different nonempty subsets $A,B$ of the positions have equal
means precisely when
$$
  \sum_i (|B|\mathbf{1}_A(i)-|A|\mathbf{1}_B(i))x_i=0.
$$
The coefficients sum to zero. If all internal coefficients vanish,
the relation is impossible, since at least one coefficient is nonzero
and the two endpoints differ. Otherwise the relation has probability
at most $1/t$ by fixing all but one label with a nonzero coefficient.

Suppose $|A|\ne|B|$ and both $A\setminus B$ and $B\setminus A$ contain
an internal position. Choose one in each, with absolute coefficients
$a\lt b$. Fix all other labels and group the $t$ possible values for
the first position in consecutive pairs. At most one member of a pair
can be used, since a difference of one in this label would require a
difference of absolute value $a/b$ in the second. For each usable value
the second label is unique. The probability is thus at most $1/(2t)$.

There are at most $(4^n-\binom{2n}{n})/2$ unordered pairs of subsets
with different sizes, by $\sum_k\binom nk^2=\binom{2n}{n}$. The stronger
estimate may fail for at most $16\cdot3^{n-2}$ of these pairs. Orient
such a pair so that $A\setminus B$ has no internal position. The
membership bits have three possibilities at each internal position
and four at either endpoint.

For two equally large sets cancel the intersection. This gives
disjoint nonempty sets of equal size and sum. There are fewer than
$3^n/2$ unordered disjoint nonempty pairs, even without the size
restriction. Consequently the probability $P$ of any collision satisfies
$$
4tP\le4^n-\binom{2n}n+32\cdot3^{n-2}+2\cdot3^n
     =4^n-\binom{2n}n+50\cdot3^{n-2}.
$$
At $n=13$ we have $\binom{26}{13}=10400600>8857366=50\cdot3^{11}+16$.
The ratio of consecutive central binomial coefficients is
$4-2/(n+1)>3$, so the strict inequality persists. We get
$4tP\lt4^n-16=4t$. For some choice even the singleton means are
distinct and all the required inequalities hold.

For $2\le n\le12$ take the first $n-1$ terms of
$$
1,2,4,8,16,32,104,321,1010,3056,9477
$$
and append $M$. The full list has $2047$ distinct nonempty subset means.
One finite certificate assigns to each nonempty subset the integer
$\lfloor32\,\mathrm{sum}/\mathrm{size}\rfloor$ and checks that these
integers are distinct. Every prefix inherits distinct means.
For the prefix $S$ of length $n-1$, direct computation gives
$n\sum_{x\in S}x\lt4^{n-1}-1\le M$. The total contribution of the
prefix in a collision therefore has absolute value less than $M$.
The coefficient of $M$ must vanish. If both subsets contain $M$ they
have equal sizes, and cancelling $M$ gives a collision in the prefix.
Omitting $M$ from both subsets also contradicts the prefix property.
```

The stronger comparison $T(n)/a(n)\to1$ remains a separate question.

## Formal statements

The [formulation by sturdy4days](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a259544.lean)
uses cross multiplication to compare means. Here we use rational means
on nonempty subsets and prove the equivalence in the formalization.

```{literalinclude} ../../lean/Lemmata/DistinctSubsetMeans/Statement.lean
:language: lean
:start-after: -- DOCS_BEGIN_STATEMENT
:end-before: -- DOCS_END_STATEMENT
```

```{literalinclude} ../../lean/Lemmata/DistinctSubsetMeans/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/distinct-subset-means.md
```
