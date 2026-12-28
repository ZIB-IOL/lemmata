---
title: A counterexample to Das’s unitary Zumkeller conjecture
numbering:
  headings: false
---

```{include} ../_generated/provenance/das-unitary-zumkeller.md
```

A positive divisor $d$ of a positive integer $n$ is *unitary* if
$\gcd(d,n/d)=1$. A set of divisors is balanced when it splits into two
nonempty parts with equal sum. @das2024unitary, Conjecture 3.1, asks
whether the proper unitary divisors of every even unitary Zumkeller
number are balanced.

A number is a *unitary Zumkeller number* if its unitary divisors are balanced, and a *unitary
half-Zumkeller number* if its proper unitary divisors, the unitary divisors other than the
number itself, are balanced. These are the sequences [A290466](https://oeis.org/A290466) and
[A290467](https://oeis.org/A290467) of the OEIS. For all divisors in place of the unitary ones,
the statement that every even Zumkeller number is half-Zumkeller is a conjecture of Clark et
al.; as far as we know it is open, and Peng and Bhaskara Rao showed that it holds below
$7.2 \cdot 10^9$ [@peng2013zumkeller, Conjecture 2 and Proposition 48]. For unitary divisors
it fails.

```{prf:definition} Unitary divisors
:label: def-das-unitary-zumkeller-unitary
:nonumber:

For a natural number $n$, the set $U(n)$ consists of the positive divisors $d$ of $n$ with
$\gcd(d, n/d) = 1$.
```

```{prf:definition} Balanced sets
:label: def-das-unitary-zumkeller-balanced
:nonumber:

A finite set $s$ of natural numbers is *balanced* if it has a subset $a$ such that $a$ and
$s \setminus a$ are not empty and have the same sum.
```

```{prf:definition} The conjecture
:label: def-das-unitary-zumkeller-conjecture
:nonumber:

*Conjecture 3.1 of Das* is the statement: for every even number $n > 0$, if $U(n)$ is
balanced, then $U(n) \setminus \{n\}$ is balanced.
```

```{prf:theorem} Explicit counterexample
:label: thm-das-unitary-zumkeller

The number $492011520$ is even and its unitary divisors are balanced,
but its proper unitary divisors are not balanced.
```

```{prf:proof} of [](#thm-das-unitary-zumkeller)
:nonumber:

Write $n=qm$ where $q=32768=2^{15}$ and $m=15015=3\cdot5\cdot7\cdot11\cdot13$.
The unitary divisors of $n$ comprise the divisors of $m$ and their
$q$-multiples. The divisors of $m$ sum to $32256$, and the subset
$\{15015,1001,77,35\}$ sums to $16128$. Taking this subset and its
$q$-multiples gives half of the full unitary divisor sum.

Removing $n$ leaves total sum $564985344$. Half of this is $282492672$,
which has remainder $32512$ modulo $32768$. For any subset of the
proper unitary divisors, its sum modulo $q$ is the sum of its unscaled
terms: all scaled terms are zero modulo $q$, and the unscaled terms
sum to at most $32256<q$. The required remainder $32512$ is therefore
unattainable.
```

```{prf:theorem} Refutation
:label: thm-das-unitary-zumkeller-refutation

Das’s Conjecture 3.1 is false.
```

```{prf:proof} of [](#thm-das-unitary-zumkeller-refutation)
:nonumber:

Apply the conjecture to the even integer in [](#thm-das-unitary-zumkeller).
```

## The obstruction in general

The argument for $492011520$ uses two facts about its odd part $m = 15015$: the unitary
divisors of $m$ are balanced, and their sum $32256$ is less than $2^{15}$. Write
$\sigma^*(m)$ for the sum of the unitary divisors of $m$.

```{prf:lemma} The unitary divisors of $2^k m$
:label: lem-das-unitary-zumkeller-two-pow-mul
:nonumber:

Let $m$ be odd. Then $U(2^k m) = U(m) \cup 2^k\, U(m)$: the unitary divisors of $2^k m$ are
the unitary divisors of $m$ and their multiples by $2^k$.
```

A unitary divisor $d$ of $2^k m$ and its cofactor are coprime, so one of the two is odd. If
$d$ is odd, it divides $m$ and is a unitary divisor of $m$. If the cofactor is odd, $2^k$
divides $d$, and $d / 2^k$ is a unitary divisor of $m$. Conversely the numbers on the right
are unitary divisors of $2^k m$.

```{prf:theorem} The obstruction
:label: thm-das-unitary-zumkeller-not-half
:nonumber:

Let $m$ be odd and $2^k \gt \sigma^*(m)$. Then the proper unitary divisors of $2^k m$ are not
balanced: $2^k m$ is not a unitary half-Zumkeller number.
```

Put $q = 2^k$. A set of unitary divisors of $q m$ consists of some elements of $U(m)$, with
sum $x$, and of the multiples by $q$ of some elements of $U(m)$, with sum $q y$. Its sum is
$x + q y$ with $0 \le x \le \sigma^*(m) \lt q$, so the sum determines $x$ and $y$. If the
proper unitary divisors were split into two parts with equal sum, the two parts would have
the same $x$ and the same $y$. Their values of $x$ add up to $\sigma^*(m)$, and their values
of $y$ add up to $\sigma^*(m) - m$, since the divisor $q m$ is left out. So $\sigma^*(m)$ and
$\sigma^*(m) - m$ would both be even, and $m$ would be even.

```{prf:proposition} Unitary Zumkeller numbers with a large power of two
:label: prop-das-unitary-zumkeller-iff
:nonumber:

Let $m$ be odd and $2^k \gt \sigma^*(m)$. Then $2^k m$ is a unitary Zumkeller number if and
only if $m$ is.
```

By the same argument, a split of $U(2^k m)$ into two parts with equal sum has the same value
of $x$ in both parts, so the elements of $U(m)$ in the two parts form a split of $U(m)$.
Conversely, a split of $U(m)$ into the parts $a$ and $b$ gives the split of $U(2^k m)$ into
$a \cup 2^k a$ and $b \cup 2^k b$. This direction is Proposition 2.3 of @das2024unitary for
the prime $2$, and it holds for every $k$.

```{prf:theorem} A family of counterexamples
:label: thm-das-unitary-zumkeller-family
:nonumber:

Let $m$ be an odd unitary Zumkeller number and $2^k \gt \sigma^*(m)$. Then $2^k m$ is an even
unitary Zumkeller number that is not a unitary half-Zumkeller number.
```

```{prf:corollary} Infinitely many counterexamples
:label: cor-das-unitary-zumkeller-powers
:nonumber:

For every $k \ge 15$ the number $2^k \cdot 15015$ is an even unitary Zumkeller number that is
not a unitary half-Zumkeller number.
```

```{prf:proposition} Smaller powers of two
:label: prop-das-unitary-zumkeller-smaller-powers
:nonumber:

For $1 \le k \le 14$ the number $2^k \cdot 15015$ is a unitary half-Zumkeller number.
```

The number $15015$ is squarefree, so its unitary divisors are its $32$ divisors. Their sum
is $32256 \lt 2^{15}$, and the set $\{15015, 1001, 77, 35\}$ has half of this sum. So the
theorem applies for $k \ge 15$, and $k = 15$ gives $492011520$. For each smaller $k$ the
formal proof of the proposition has a split of the proper unitary divisors; for
$2 \cdot 15015 = 30030$ one part is $\{15015, 154, 182, 2002, 6006, 10010\}$.

## The smallest counterexample

A computer search shows that $492011520$ is the smallest counterexample to the conjecture.
This is a computation outside Lean; it is not one of the formal statements of the entry.

- Among the even numbers $n \le 492011520$, exactly $34378648$ satisfy
  $\sigma^*(n) \ge 2n$, which is necessary for a unitary Zumkeller number.
- Of these, $18161$ are not unitary Zumkeller numbers.
- For each of the remaining $34360487$ numbers except $492011520$, the search finds a split
  of the proper unitary divisors into two parts with equal sum.

Up to $4 \cdot 10^9$ the search finds fifteen counterexamples. All of them belong to the
family above:

| odd part $m$ | $\sigma^*(m)$ | exponents $k$ with $2^k m \le 4 \cdot 10^9$ a counterexample |
| --- | --- | --- |
| $15015$ | $32256$ | $15, 16, 17, 18$ |
| $19635$ | $41472$ | $16, 17$ |
| $21945$ | $46080$ | $16, 17$ |
| $23205$ | $48384$ | $16, 17$ |
| $25935$ | $53760$ | $16, 17$ |
| $26565$ | $55296$ | $16, 17$ |
| $31395$ | $64512$ | $16$ |

The seven odd parts are the smallest odd numbers $m$ with $\sigma^*(m) \ge 2m$. The later example below is outside this family.

The [search script](search.jl) is written in Julia. It writes $n = 2^k m$ with $m$ odd and
decides each subset sum problem by a depth first search over the proper unitary divisors;
where the search gives up, it uses the sums $x + 2^k y$ from the proof above, with the set
of all sums of unitary divisors of $m$. With `VERIFY=1` every answer "not a unitary Zumkeller
number" of the first method is confirmed by the second. The first range takes seconds, the
range up to $4 \cdot 10^9$ about twenty minutes on twenty threads.

:::{note}
**Added on merging.** The entry was contributed with the explicit counterexample and the
refutation, Theorems 1 and 2. While reviewing it for the merge, the maintainers noticed that
its argument shows more: the obstruction in general with the family of counterexamples, and,
with a computer search, that $492011520$ is the smallest counterexample. These are immediate
consequences of the argument of the entry and were added for completeness.
:::

## A counterexample outside the sufficient condition

```{prf:theorem} The sufficient condition is not necessary
:label: thm-das-unitary-zumkeller-outside-sum-bound
:nonumber:

Let $m=15015\cdot133157$ and $n=2^{32}m=8587152977905582080$.
Then $2^{32}\lt\sigma^*(m)$, and $n$ is a unitary Zumkeller number
but not a unitary half-Zumkeller number.
```

Put $a=133157$ and $q=2^{32}$. The prime $a$ does not divide $15015$.
For $W=\{15015,1001,77,35\}$, each of the four disjoint blocks of
unitary divisors has half its sum in the corresponding copy of $W$:
$$
W,\qquad aW,\qquad qW,\qquad qaW.
$$
Their union therefore witnesses that $U(n)$ is balanced.

Put $S=\sigma^*(m)=4295144448$ and $r=(S-q)/2=88576$.
Half the sum of the proper unitary divisors is
$$
H=\frac{S+q(S-m)}{2}.
$$
Since $S-m$ is odd, $H\equiv r\pmod q$. Any half-sum of the proper
divisors would therefore use odd terms of total $r$ or $r+q$,
the only values in $[0,S]$ with that residue. Taking complements
within $U(m)$ exchanges these totals. Yet no subset of $U(m)$
sums to $r$: without a term from $aU(15015)$ its sum is at most
$32256$, and with such a term its sum is at least $133157$.
This rules out a balanced split of the proper unitary divisors.

## A coprime factor

The previous example has two large prime powers. Grouping them into one factor
explains why the example works and gives a way to vary the odd part.

```{prf:theorem} A sufficient condition for a coprime factor
:label: thm-das-unitary-zumkeller-coprime-factor
:nonumber:

Let $a$ be a positive even integer and $b$ an odd unitary Zumkeller number
coprime to $a$. If
$$
  (\sigma^*(a)-a)\sigma^*(b) \lt a,
$$
then $ab$ is an even unitary Zumkeller number whose proper unitary divisors
are not balanced.
```

```{prf:proof} of [](#thm-das-unitary-zumkeller-coprime-factor)
:nonumber:

Since $a$ and $b$ are coprime, each unitary divisor of $ab$ has a unique
expression $de$ with $d\in U(a)$ and $e\in U(b)$. Copy a balanced partition
of $U(b)$ into every block $dU(b)$. This gives the full partition, as in
Corollary 2.1 of @das2024unitary.

Removing $ab$ changes only the block $aU(b)$. After division by $a$ its
remaining terms sum to $\sigma^*(b)-b$, which is odd because $U(b)$ is
balanced and $b$ is odd. In any partition, the difference between the two
sums from this block is therefore an odd multiple of $a$. All other blocks
together sum to $(\sigma^*(a)-a)\sigma^*(b)\lt a$, too little to cancel
that difference.
```

For $a=2^k$ with $k\ge 1$ this recovers [](#thm-das-unitary-zumkeller-family).
A second prime power allows a different choice of $a$.

```{prf:corollary} Two prime powers
:label: cor-das-unitary-zumkeller-two-prime-powers
:nonumber:

Let $b$ be an odd unitary Zumkeller number and $p$ an odd prime not dividing
$b$. For positive integers $k,t$ put $q=2^k$, $P=p^t$, $m=Pb$ and $n=qm$.
If
$$
  \sigma^*(b)(1+q+P) \lt qP,
$$
then $m$ is odd, $\sigma^*(m)=(1+P)\sigma^*(b)$ and $n$ is an even unitary
Zumkeller number whose proper unitary divisors are not balanced.
```

```{prf:proof} of [](#cor-das-unitary-zumkeller-two-prime-powers)
:nonumber:

The two blocks of $U(m)$ are $U(b)$ and $P U(b)$, giving the stated sum.
The proper unitary divisors of $a=qP$ are $1,q,P$. Apply
[](#thm-das-unitary-zumkeller-coprime-factor).
```

For $b=15015$ we have $\sigma^*(b)=32256$. Taking $q=2^{32}$ and
$P=133157$ gives $qP-32256(1+q+P)=433362199989248$. Thus the corollary
also proves [](#thm-das-unitary-zumkeller-outside-sum-bound).

```{literalinclude} ../../lean/Lemmata/DasUnitaryZumkeller/Outside.lean
:language: lean
:start-after: -- DOCS_BEGIN_BLOCKS
:end-before: -- DOCS_END_BLOCKS
```

```{prf:corollary} A fixed power of two
:label: cor-das-unitary-zumkeller-fixed-two-power
:nonumber:

For every integer $t\ge 1$, put $m=63521^t\cdot15015$. Then $m$ is odd,
$$
  \sigma^*(m)=32256(1+63521^t)\gt 2^{16},
$$
and $2^{16}m$ is an even unitary Zumkeller number whose proper unitary
divisors are not balanced.
```

```{prf:proof} of [](#cor-das-unitary-zumkeller-fixed-two-power)
:nonumber:

The prime $63521$ is coprime to $15015$. With $q=65536$ and $P=63521^t$,
the required inequality in [](#cor-das-unitary-zumkeller-two-prime-powers)
holds because
$$
  qP-32256(1+q+P)=33280P-32256\cdot65537
  \ge 33280\cdot63521-32256\cdot65537=17408.
$$
The formula for $\sigma^*(m)$ gives the strict lower bound already at $t=1$.
```

```{literalinclude} ../../lean/Lemmata/DasUnitaryZumkeller/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_OUTSIDE
:end-before: -- DOCS_END_OUTSIDE
```

## Density of the ratios

The preceding family has unbounded $\sigma^*(m)/2^{16}$. Allowing the power
of two to vary lets us place the ratio in any prescribed positive interval.

```{prf:lemma} Approximating a prescribed ratio
:label: lem-das-unitary-zumkeller-dense-ratios
:nonumber:

For real numbers $0\lt u\lt v$ and any natural number $B$, there exist
positive integers $k,t$ with $k\ge B$ such that $q=2^k$ and $P=17^t$ satisfy
$$
  32256(1+q+P)\lt qP,\qquad
  u\lt\frac{32256(1+P)}q\lt v.
$$
```

```{prf:proof} of [](#lem-das-unitary-zumkeller-dense-ratios)
:nonumber:

The numbers $t\log 17-k\log 2$ meet every open interval even if we impose
any common lower bound on $k,t$. Indeed, $\log 17/\log 2$ is irrational
since no positive power of $17$ is even. By the pigeonhole principle, two
of the fractional parts of $j\log 17/\log 2$, for $0\le j\le N$, lie in
the same one of $N$ equal half-open subintervals of $[0,1)$. Their difference gives
a step $i\log 17-h\log 2$ with $i,h$ positive integers and absolute value
strictly between $0$ and $(\log 2)/N$. Choose $N$ so that this is less
than the interval length. For a positive step start below the interval by
taking $k$ large, and for a negative step start above it by taking $t$ large.
Adding the step repeatedly increases both exponents. The first value strictly
past the nearer endpoint lies inside the interval.

Put $w=(u+v)/2$. Apply this fact to the interval
$(\log(u/32256),\log(w/32256))$, choosing the lower bound large enough
that $k\ge B$, $q,P\ge65536$ and $32256/q\lt v-w$. Then
$u\lt32256P/q\lt w$, and adding $32256/q$ gives the required ratio.
The other inequality follows from
$$
  32256\left(\frac1{qP}+\frac1P+\frac1q\right)
  \le 32256\left(\frac1{65536^2}+\frac2{65536}\right)\lt1.
$$
```

```{prf:theorem} Dense ratios for counterexamples
:label: thm-das-unitary-zumkeller-dense-ratios
:nonumber:

Given $0\lt u\lt v$ and a natural number $B$, there exist positive integers
$k,t$ with $k\ge B$ such that $m=17^t\cdot15015$ is odd,
$$
  u\lt \frac{\sigma^*(m)}{2^k}\lt v,
$$
and $2^km$ is an even unitary Zumkeller number whose proper unitary
divisors are not balanced.
```

```{prf:proof} of [](#thm-das-unitary-zumkeller-dense-ratios)
:nonumber:

Take $q,P$ from [](#lem-das-unitary-zumkeller-dense-ratios).
Since $17$ is coprime to $15015$, apply
[](#cor-das-unitary-zumkeller-two-prime-powers) with $p=17$ and $b=15015$.
Its formula for $\sigma^*(m)$ gives the required ratio.
```

Thus every positive open interval contains ratios from infinitely many
distinct counterexamples, since their exponents $k$ are unbounded.
This concerns the ratios only. It gives no estimate for the proportion
of integers that are counterexamples.

```{literalinclude} ../../lean/Lemmata/DasUnitaryZumkeller/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_DENSITY
:end-before: -- DOCS_END_DENSITY
```

```{literalinclude} ../../lean/Lemmata/DasUnitaryZumkeller/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/das-unitary-zumkeller.md
```
