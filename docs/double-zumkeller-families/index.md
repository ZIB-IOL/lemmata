---
title: Double Zumkeller numbers and sums of unitary divisors
numbering:
  headings: false
---

```{include} ../_generated/provenance/double-zumkeller-families.md
```

The divisors of $6$ split as $\{6\}$ and $\{1,2,3\}$. The sums agree, but the
sizes differ. For $30$, take the same split twice, reversing the sides on the
copy multiplied by $5$. The two parts are now $\{6,5,10,15\}$ and
$\{1,2,3,30\}$, each of size four and sum $36$. We use this construction to
study two progressions proposed by Ivan N. Ianakiev, then classify
two families obtained by adjoining prime powers.

Write $D(n)$ for the set of positive divisors of $n$ and $U(n)$ for the
unitary divisors, those $d\in D(n)$ with $\gcd(d,n/d)=1$. A set is *balanced*
if it splits into two nonempty parts of equal sum. This is the condition
on $U(n)$ in the definition of a unitary Zumkeller number [@das2024unitary].

```{prf:definition} Equal sizes and equal sums
:label: def-double-zumkeller-families-balance
:nonumber:

A finite set $D$ of natural numbers is *doubly balanced* if it has a subset
$A$ such that
$$
  |A|=|D\setminus A|,\qquad
  \sum_{d\in A}d=\sum_{d\in D\setminus A}d.
$$
```

In each row, $n$ is positive. We identify a sequence with its set of terms.

| Sequence | Condition on $n$ |
| --- | --- |
| [A347063](https://oeis.org/A347063) | $D(n)$ is doubly balanced. |
| [A376862](https://oeis.org/A376862) | $D(n)$ is doubly balanced and $U(n)$ is balanced. |
| [A380289](https://oeis.org/A380289) | $U(n)$ is doubly balanced. |
| [A293188](https://oeis.org/A293188) | A subset of $U(n)\setminus\{n\}$ sums to $n$. |
| [A342398](https://oeis.org/A342398) | A subset of $U(n)\setminus\{1,n\}$ sums to $n$. |

## Two progressions from the divisors of 6

Suppose $\gcd(m,r)=1$. Multiplication identifies $D(m)\times D(r)$ with
$D(mr)$, since each prime dividing $mr$ occurs in just one factor. The same
bijection restricts to $U(m)\times U(r)$ and $U(mr)$, since a unitary
divisor takes either all or none of each prime power.

Let $F$ denote either $D$ or $U$. If $F(m)$ is balanced and $|F(r)|$ is
even, then $F(mr)$ is doubly balanced. Indeed, each $v\in F(r)$ gives a
disjoint copy $vF(m)$. Use a fixed balanced partition in half of the copies
and exchange the two sides in the other half. Every copy contributes
equal sums, and the differences in size cancel in pairs.

```{prf:theorem} The progression in A376862
:label: thm-double-zumkeller-families-ordinary

For every integer $k\ge 0$, the number $30+36k$ belongs to A376862.
```

```{prf:theorem} The progression in A380289
:label: thm-double-zumkeller-families-unitary

For every integer $k>0$ with $k\equiv 0$ or $2\pmod 3$, the number $12k+6$
belongs to A380289.
```

```{prf:proof} of [](#thm-double-zumkeller-families-ordinary) and [](#thm-double-zumkeller-families-unitary)
:nonumber:

For every $r>1$ the involution $d\mapsto r/d$ on $U(r)$ has no fixed point.
A fixed point would satisfy $\gcd(d,d)=1$ and hence $r=d^2=1$.
Thus whenever $r>1$ is coprime to $6$, the split of
$U(6)=D(6)$ in the introduction gives a double balance of $U(6r)$.

For the first progression, take $r=5+6k$. It is coprime to $6$ and is
$2$ modulo $3$, so it cannot be a square. The same involution pairs all
of $D(r)$ without fixed points. We therefore also have a double balance
of $D(6r)$, as required for A376862.

For the second, take $r=2k+1$. The conditions give $r>1$ and
$r\equiv 1$ or $5\pmod 6$, which suffice for the unitary conclusion.
```

## Which unitary divisors sum to a multiple of 70?

Throughout this section $p>7$ is prime, $e\ge 1$ and $q=p^e$. Put
$$
  T=D(70)=U(70)=\{1,2,5,7,10,14,35,70\}.
$$
The sum of $T$ is $144$, and $\{2,70\}$ sums to $72$.

```{prf:proposition} Two partitions for odd exponents
:label: prop-double-zumkeller-families-seventy

For every integer $t\ge 0$, the number $70p^{2t+1}$ belongs to both
A376862 and A380289.
```

```{prf:proof} of [](#prop-double-zumkeller-families-seventy)
:nonumber:

Apply the two orientations of the split of $T$ to the $2t+2$ ordinary
divisors and to the two unitary divisors of $p^{2t+1}$, respectively.
```

```{prf:theorem} Allowing the divisor 1
:label: thm-double-zumkeller-families-proper

The number $70q$ belongs to A293188 if and only if $q\le 144$.
```

```{prf:proof} of [](#thm-double-zumkeller-families-proper)
:nonumber:

The proper unitary divisors of $70q$ form the disjoint union of $T$ and
$q(T\setminus\{70\})$. Any representation of $70q$ therefore gives
$$
  70q=x+qy,
$$
where $x$ is a subset sum of $T$ and $y$ is a subset sum of
$T\setminus\{70\}$. The latter set has sum $74$ and no subset of sum $4$,
so $y\ne70$. Consequently $x$ is a positive multiple of $q$ and
$q\le x\le 144$.

Conversely, every odd integer up to $144$ is a subset sum of $T$. To see
this, start with the set of sums $\{0\}$ and, for each divisor $d$ in
increasing order, replace the current set $S$ by $S\cup(d+S)$. The missing
sums between zero and the current total are as follows.

| Last divisor added | Total | Missing sums |
| --- | --- | --- |
| $2$ | $3$ | none |
| $5$ | $8$ | $4$ |
| $7$ | $15$ | $4,11$ |
| $10$ | $25$ | $4,21$ |
| $14$ | $39$ | $4,35$ |
| $35$ | $74$ | $4,70$ |
| $70$ | $144$ | $4,140$ |

For $q\le 144$, choose $x=q$ and
$y=1+2+7+10+14+35=69$. This gives the desired sum.
```

```{prf:theorem} Excluding the divisor 1
:label: thm-double-zumkeller-families-without-one

The number $70q$ belongs to A342398 if and only if $q\le 144$ and
$$
  q\notin \{83,97,109,113,137,139\}.
$$
```

```{prf:proof} of [](#thm-double-zumkeller-families-without-one)
:nonumber:

Only the unscaled part changes. Now $x$ must be a positive multiple of $q$
among the subset sums of $T\setminus\{1\}$. As before, $q\le 144$ is
necessary. The subset sums of $\{2,5,7,10,14\}$ are
$$
  S=\{0,2,5,7,9,10,12,14,15,16,17,19,21,22,23,24,26,28,29,31,33,36,38\}.
$$
The possible values of $x$ are thus the four translates $S+j$ with
$j\in\{0,35,70,105\}$. Among integers $1<q\le144$ coprime to $210$, the
ones missing from these translates are
$$
  11,13,41,43,53,67,\quad 83,97,109,113,137,139.
$$
Our prime powers are coprime to $210$. If $q$ is available, again use
$x=q$ and $y=69$. For each of the first six missing values, $2q$ is
available, so take $x=2q$ and $y=2+7+10+14+35=68$. For the last six,
$2q>143$, the largest possible $x$. Hence no positive multiple works.
```

```{prf:corollary} Simultaneous failures of two proposed inclusions
:label: cor-double-zumkeller-families-inclusions

If $t\ge 0$ is an integer and $p^{2t+1}>144$, then $70p^{2t+1}$ belongs
to A376862 and A380289 and to neither A293188 nor A342398.
```

```{prf:proof} of [](#cor-double-zumkeller-families-inclusions)
:nonumber:

Combine [](#prop-double-zumkeller-families-seventy) with
[](#thm-double-zumkeller-families-proper). Excluding $1$ only restricts
the permitted subset further.
```

Even a fixed $p=11$ gives infinitely many such examples as $t$ increases.
For $e=1$ the obstruction when $p>144$ also follows from the familiar
fact that multiplying a weird number by a prime larger than its divisor
sum gives another weird number, recorded in [A006037](https://oeis.org/A006037).
Here $70$ is weird and $70p$ is squarefree. For $e>1$ the unitary
divisors use only the two extreme powers $1$ and $p^e$, even though all
the intermediate powers occur among the ordinary divisors.

Several individual examples are already in the data. In 2009 Alois P.
Heinz gave an equal-size split for $10430=70\cdot149$ in A006037.
[Robert Israel’s table for A376862](https://oeis.org/A376862/b376862.txt)
also contains $5390$ at index $361$ and $10430$ at index $694$.
Both are absent from [the table for A293188](https://oeis.org/A293188/b293188.txt).
The earlier value $5390=70\cdot77$ lies outside the prime-power family.
The distinction between the two subset-sum conditions is visible at
$5810=70\cdot83$, listed in A293188 and absent from
[the table for A342398](https://oeis.org/A342398/b342398.txt).

## The progression through 12

The comment on A347063 dated October 1, 2024 proposes that $18k+12$
always belongs to A347063 for $k\ge 1$. The gap between $3465$ and $3472$
in [David A. Corneth’s table](https://oeis.org/A347063/b347063.txt)
already omits $3468=12\cdot17^2=18\cdot192+12$. A [November note on A347063](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A347063/COUNTEREXAMPLE.md)
already rules out $12p^2$ for every prime $p\ge17$.
The next result extends that modular argument to any exponent and
settles the remaining primes $5,7,11,13$ by an explicit construction.

```{prf:theorem} Classification for a prime power times 12
:label: thm-double-zumkeller-families-twelve

For every prime $p\ge5$ and integer $e\ge1$,
$$
  12p^e\in\mathrm{A347063}
  \quad\Longleftrightarrow\quad
  e\text{ is odd or }p\le13.
$$
```

```{prf:proof} of [](#thm-double-zumkeller-families-twelve)
:nonumber:

Let $B=D(12)=\{1,2,3,4,6,12\}$. Its only subsets of sum $14$ are
$\{2,12\}$ and $\{1,3,4,6\}$. Indeed, if $12$ is chosen, one must also
choose $2$, and the other possibility is the complement.

The divisor set consists of the $e+1$ disjoint copies $p^i B$,
$0\le i\le e$. If $e$ is odd, use the split just described in opposite
orientations on pairs of copies.

Suppose $p>14$ and choose a subset of half the total sum. Write $x_i$
for the sum of the coefficients chosen in copy $i$. Then
$$
  \sum_{i=0}^e (x_i-14)p^i=0,\qquad |x_i-14|\le14.
$$
Reducing modulo $p$ forces $x_0=14$. Dividing by $p$ and repeating
forces $x_i=14$ for all $i$. Each copy contributes two or four elements,
so the total number chosen is even. When $e$ is even, half the size of
the divisor set is $3(e+1)$, which is odd. This rules out a double balance.

It remains to handle positive even exponents for $p=5,7,11,13$.
For $e=2$, the table gives subsets $X_i\subseteq B$ for which
$X_0\cup pX_1\cup p^2X_2$ contains nine elements and has sum
$14(1+p+p^2)$.

| $p$ | $X_0$ | $X_1$ | $X_2$ |
| --- | --- | --- | --- |
| $5$ | $\{4\}$ | $\{1,2,3\}$ | $\{1,2,3,4,6\}$ |
| $7$ | $\varnothing$ | $\{1,2,3,4,6\}$ | $\{1,3,4,6\}$ |
| $11$ | $\{3\}$ | $\{2,3,4,6\}$ | $\{1,3,4,6\}$ |
| $13$ | $\{1\}$ | $\{2,3,4,6\}$ | $\{1,3,4,6\}$ |

To increase $e$ by two, multiply both parts of the old partition by $p^2$
and use opposite orientations of the split of $B$ on $B$ and $pB$.
This preserves both equalities and completes the classification.
```

```{literalinclude} ../../lean/Lemmata/DoubleZumkellerFamilies/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/double-zumkeller-families.md
```
