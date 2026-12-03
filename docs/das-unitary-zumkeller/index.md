---
title: A counterexample to Das’s unitary Zumkeller conjecture
---

```{include} ../_generated/provenance/das-unitary-zumkeller.md
```

A positive divisor $d$ of a positive integer $n$ is *unitary* if
$\gcd(d,n/d)=1$. A set of divisors is balanced when it splits into two
nonempty parts with equal sum. @das2024unitary, Conjecture 3.1, asks
whether the proper unitary divisors of every even unitary Zumkeller
number are balanced.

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

```{literalinclude} ../../lean/Lemmata/DasUnitaryZumkeller/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/das-unitary-zumkeller.md
```
