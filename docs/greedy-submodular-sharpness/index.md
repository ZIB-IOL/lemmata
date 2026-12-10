---
title: "Greedy adapts to sharpness [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/greedy-submodular-sharpness.md
```

:::{note}
This entry formalizes results of the paper *On the Unreasonable Effectiveness of the Greedy
Algorithm: Greedy Adapts to Sharpness* by Alfredo Torrico, Mohit Singh and Sebastian Pokutta
[@torrico2020greedy]: the guarantees of the greedy algorithm under monotonic and submodular
sharpness, static and dynamic (Theorems 1 to 4, Observation 1), the classical guarantee (Corollary
1), the basic facts about sharpness (Lemmas 1 and 2) and linear functions (Proposition 2), with
corrections to Lemma 1 (3) and Proposition 4; numbers refer to the arXiv version.
:::

Maximizing a monotone submodular set function subject to a cardinality constraint is NP-hard, and
the greedy algorithm, which adds an element of largest marginal value $k$ times, guarantees the
factor $1 - 1/e$, which is best possible in the worst case. In practice greedy does much better. The
paper explains this with *sharpness*, the discrete analogue of the Hölderian error bounds of
continuous optimization: near an optimal solution the function still gains a lot. Greedy adapts to
sharpness without knowing its parameters, and the guarantee improves from $1 - 1/e$ to
$1 - (1 - \theta/c)^{1/\theta}$, which tends to $1 - e^{-1/c}$ as $\theta \to 0$ and equals $1/c$
for $\theta = 1$.

## The problem and the greedy algorithm

```{prf:definition} Submodular functions
:label: def-greedy-submodular-sharpness-submodular
:nonumber:

For a set function $f$ on the finite subsets of a type, the *marginal value* of $e$ at $S$ is
$f_S(e) = f(S + e) - f(S)$. The function $f$ is *submodular* if $f_B(e) \le f_A(e)$ for all
$A \subseteq B$ and $e \notin B$, and *monotone* if $f(A) \le f(B)$ for $A \subseteq B$.
```

```{prf:definition} Optimal solutions
:label: def-greedy-submodular-sharpness-optimal
:nonumber:

For a finite ground set $V$ and $k \ge 1$, a set $S^\star \subseteq V$ with $|S^\star| \le k$ is an
*optimal solution* of $\max\{f(S) : S \subseteq V, |S| \le k\}$ if $f(S) \le f(S^\star)$ for all
feasible $S$.
```

```{prf:definition} The greedy algorithm
:label: def-greedy-submodular-sharpness-greedy
:nonumber:

A *run of the greedy algorithm* (Algorithm 1) consists of sets $S_0 = \emptyset$ and
$S_{i+1} = S_i + e_i$ for $i \lt k$, where $e_i \in V \setminus S_i$ has the largest marginal value
$f_{S_i}(e_i)$ among the elements of $V \setminus S_i$. The output is $S^g = S_k$.
```

## Sharpness

Monotonic sharpness measures the distance of $S$ from $S^\star$ by $|S^\star \setminus S|$ and asks
for a large total marginal value of the missing elements.

```{prf:definition} Monotonic sharpness
:label: def-greedy-submodular-sharpness-monotonic
:enumerator: 1

Let $c \ge 1$ and $\theta \in (0, 1]$. The function $f$ is *$(c, \theta)$-monotonic sharp* with
respect to an optimal solution $S^\star$ if for all $S \subseteq V$ with $|S| \le k$

$$
\sum_{e \in S^\star \setminus S} f_S(e)
  \ge \Big(\frac{|S^\star \setminus S|}{kc}\Big)^{1/\theta} f(S^\star) .
$$
```

Submodular sharpness measures the distance by the gap $f(S^\star) - f(S)$ and asks for a single
element with a large marginal value, a Polyak–Łojasiewicz inequality in the $\ell_\infty$-norm.

```{prf:definition} Submodular sharpness
:label: def-greedy-submodular-sharpness-submodular-sharp
:enumerator: 3

Let $c \ge 1$ and $\theta \in (0, 1]$. The function $f$ is *$(c, \theta)$-submodular sharp* with
respect to $S^\star$ if every $S \subseteq V$ with $|S| \le k$ and $f(S) \lt f(S^\star)$ has an
element $e \in S^\star \setminus S$ with

$$
f_S(e) \ge \frac{1}{kc}\,\big(f(S^\star) - f(S)\big)^{1-\theta} f(S^\star)^\theta .
$$
```

```{prf:lemma} Basic facts on submodular sharpness
:label: lem-greedy-submodular-sharpness-facts
:enumerator: 2

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, and $S^\star$ an optimal solution.
Every $S$ with $|S| \le k$ and $f(S) \lt f(S^\star)$ has an element $e \in S^\star \setminus S$ with
$f_S(e) \ge (f(S^\star) - f(S))/k$, the inequality of submodular sharpness for $c = 1$ and
$\theta = 0$. Moreover, $(c, \theta)$-monotonic sharpness implies $(c, \theta)$-submodular
sharpness.
```

By submodularity and monotonicity,

$$
\Sigma = \sum_{e \in S^\star \setminus S} f_S(e) \ge f(S \cup S^\star) - f(S) \ge f(S^\star) - f(S),
$$

and some element has at least the average marginal value $\Sigma/|S^\star \setminus S|$. For the
first part, $|S^\star \setminus S| \le k$. For the second, monotonic sharpness gives
$|S^\star \setminus S| \le kc\,(\Sigma/f(S^\star))^\theta$, so the average is at least
$\Sigma^{1-\theta} f(S^\star)^\theta/(kc)$.

```{prf:lemma} Monotonicity in the parameters
:label: lem-greedy-submodular-sharpness-parameters
:nonumber:

If $f$ is $(c, \theta)$-monotonic sharp, or $(c, \theta)$-submodular sharp, then it is so for all
$(c', \theta')$ with $c' \ge c$ and $0 \lt \theta' \le \theta$.
```

Both right-hand sides are powers of numbers in $[0, 1]$, namely $|S^\star \setminus S|/(kc)$ and
$(f(S^\star) - f(S))/f(S^\star)$, which decrease as the exponent grows, divided by $c$. So the best
guarantee comes from the smallest $c$ and the largest $\theta$ (Lemmas 1 and 2 of the paper).

## The guarantees

```{prf:theorem} Greedy under submodular sharpness
:label: thm-greedy-submodular-sharpness-submodular
:enumerator: 3

Let $f$ be monotone with $f(\emptyset) \ge 0$, $k \ge 1$, $c \ge 1$, $\theta \in (0, 1]$, and let
$f$ be $(c, \theta)$-submodular sharp with respect to $S^\star \subseteq V$. Then every run of the
greedy algorithm returns a set with

$$
f(S^g) \ge \Big(1 - \Big(1 - \frac{\theta}{c}\Big)^{1/\theta}\Big) f(S^\star) .
$$
```

The greedy step gains at least the marginal value of the element given by sharpness, so
$a_i = f(S_i)$ satisfies $a_{i+1} \ge h(a_i) = a_i + (a - a_i)^{1-\theta} a^\theta/(kc)$ while
$a_i \lt a = f(S^\star)$. The comparison sequence
$b_i = a\big(1 - (1 - \theta i/(ck))^{1/\theta}\big)$ satisfies $h(b_i) \ge b_{i+1}$ by Bernoulli's
inequality for the exponent $1/\theta \ge 1$; this is the convexity of
$x \mapsto (1 - \theta x/(kc))^{1/\theta}$. The map $h$ increases up to
$a\big(1 - ((1-\theta)/(kc))^{1/\theta}\big)$, by Bernoulli's inequality for the exponent
$1 - \theta \le 1$, and all $b_i$ with $i \le k$ lie below this point. So $a_i \ge b_i$ implies
$a_{i+1} \ge h(a_i) \ge h(b_i) \ge b_{i+1}$ when $a_i$ lies below the point; otherwise
$a_{i+1} \ge a_i \ge b_{i+1}$ directly. At $i = k$ this is the guarantee.

```{prf:theorem} Greedy under monotonic sharpness
:label: thm-greedy-submodular-sharpness-monotonic
:enumerator: 1

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, $k \ge 1$, $c \ge 1$,
$\theta \in (0, 1]$, and let $f$ be $(c, \theta)$-monotonic sharp with respect to an optimal
solution $S^\star$. Then every run of the greedy algorithm returns a set with
$f(S^g) \ge \big(1 - (1 - \theta/c)^{1/\theta}\big) f(S^\star)$.
```

By Lemma 2, $f$ is $(c, \theta)$-submodular sharp, and Theorem 3 applies.

```{prf:corollary} The classical guarantee
:label: cor-greedy-submodular-sharpness-classic
:enumerator: 1

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, $k \ge 1$, and $S^\star$ an optimal
solution. Every run of the greedy algorithm returns a set with $f(S^g) \ge (1 - 1/e) f(S^\star)$.
```

With $\theta = 0$ and $c = 1$ (Lemma 2) the recursion becomes
$f(S^\star) - f(S_{i+1}) \le (1 - 1/k)(f(S^\star) - f(S_i))$, so
$f(S^\star) - f(S_k) \le (1 - 1/k)^k f(S^\star) \le e^{-1} f(S^\star)$.

## The guarantee as a function of the parameters

```{prf:proposition} The guarantee
:label: prop-greedy-submodular-sharpness-guarantee
:nonumber:

Let $c \ge 1$. The guarantee $1 - (1 - \theta/c)^{1/\theta}$ is at least $1 - e^{-1/c}$ for every
$\theta \in (0, 1]$, increases with $\theta$, decreases with $c$, equals $1/c$ at $\theta = 1$, and
tends to $1 - e^{-1/c}$ as $\theta \to 0$.
```

The first bound is $1 - \theta/c \le e^{-\theta/c}$. For $\theta' \le \theta$, Bernoulli's
inequality for the exponent $\theta'/\theta \le 1$ gives
$(1 - \theta/c)^{\theta'/\theta} \le 1 - \theta'/c$, which is the monotonicity in $\theta$, and the
limit is $(1 + t/x)^x \to e^t$ with $x = 1/\theta$. So the best guarantee comes from the smallest
$c$ and the largest $\theta$ for which $f$ is sharp. This is the content of Proposition 1, which
places the best pair on the boundary of the region of feasible parameters.

## Dynamic sharpness

The parameters may also change with the size of the set, which is what the greedy algorithm sees
step by step.

```{prf:definition} Dynamic monotonic sharpness
:label: def-greedy-submodular-sharpness-dynamic-monotonic
:enumerator: 2

Let $c_0, \dots, c_{k-1} \ge 1$ and $\theta_0, \dots, \theta_{k-1} \in (0, 1]$. The function $f$ is
*dynamic $(c, \theta)$-monotonic sharp* with respect to $S^\star$ if every $S \subseteq V$ with
$|S| \lt k$ satisfies the inequality of Definition 1 with the parameters $(c_{|S|}, \theta_{|S|})$.
```

```{prf:definition} Dynamic submodular sharpness
:label: def-greedy-submodular-sharpness-dynamic-submodular
:enumerator: 4

With $c_j$ and $\theta_j$ as before, $f$ is *dynamic $(c, \theta)$-submodular sharp* with respect to
$S^\star$ if every $S \subseteq V$ with $|S| \lt k$ and $f(S) \lt f(S^\star)$ satisfies the
inequality of Definition 3 with the parameters $(c_{|S|}, \theta_{|S|})$.
```

```{prf:definition} The nested guarantee
:label: def-greedy-submodular-sharpness-nested
:nonumber:

Let $G_0 = 1$ and $G_{j+1} = \big(G_j^{\theta_j} - \theta_j/(c_j k)\big)^{1/\theta_j}$, so that

$$
G_k = \bigg(\Big(\big(1 - \tfrac{\theta_0}{c_0 k}\big)^{\theta_1/\theta_0}
  - \tfrac{\theta_1}{c_1 k}\Big)^{\theta_2/\theta_1} - \cdots
  - \tfrac{\theta_{k-1}}{c_{k-1} k}\bigg)^{1/\theta_{k-1}} .
$$
```

```{prf:theorem} Greedy under dynamic submodular sharpness
:label: thm-greedy-submodular-sharpness-dynamic-submodular
:enumerator: 4

Let $f$ be monotone with $f(\emptyset) \ge 0$, $k \ge 1$, and let $f$ be dynamic
$(c, \theta)$-submodular sharp with respect to $S^\star \subseteq V$. Then every run of the greedy
algorithm returns a set with $f(S^g) \ge (1 - G_k) f(S^\star)$.
```

```{prf:theorem} Greedy under dynamic monotonic sharpness
:label: thm-greedy-submodular-sharpness-dynamic-monotonic
:enumerator: 2

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, $k \ge 1$, and let $f$ be dynamic
$(c, \theta)$-monotonic sharp with respect to an optimal solution $S^\star$. Then every run of the
greedy algorithm returns a set with $f(S^g) \ge (1 - G_k) f(S^\star)$.
```

The recursion of Theorem 3 now uses the parameters $(c_i, \theta_i)$ in step $i$, and the comparison
values are $a(1 - G_i)$; Bernoulli's inequality gives $h_i(a(1 - G_i)) \ge a(1 - G_{i+1})$ as
before. The same inequality gives $G_{j+1} \ge G_j - G_j^{1-\theta_j}/(c_j k) \ge G_j - 1/k$, so
$G_j \ge 1 - j/k \ge 1/k$ for $j \lt k$. This keeps the nested expression well defined and puts
$a(1 - G_{j+1})$ below the point up to which $h_j$ increases, so the argument works for every $k$.
Theorem 2 follows from Theorem 4 as Theorem 1 follows from Theorem 3, set by set.

```{prf:observation} Constant parameters
:label: obs-greedy-submodular-sharpness-constant
:enumerator: 1

For constant parameters $c_j = c$ and $\theta_j = \theta$, $G_j = (1 - \theta j/(ck))^{1/\theta}$,
so Theorems 2 and 4 recover Theorems 1 and 3.
```

## Linear functions

For a linear function $f(S) = \sum_{e \in S} w_e$ the marginal values are the weights, so sharpness
no longer depends on $S$ beyond the missing part $S^\star \setminus S$.

```{prf:proposition} Linear functions
:label: prop-greedy-submodular-sharpness-linear
:enumerator: 2

Let $f(S) = \sum_{e \in S} w_e$ and $S^\star \subseteq V$ with $|S^\star| \le k$. Then $f$ is
$(c, \theta)$-monotonic sharp with respect to $S^\star$ if and only if

$$
\sum_{e \in T} w_e \ge \Big(\frac{|T|}{kc}\Big)^{1/\theta} f(S^\star)
  \qquad \text{for all } T \subseteq S^\star .
$$
```

Every $T \subseteq S^\star$ is the missing part $S^\star \setminus S$ of the feasible set
$S = S^\star \setminus T$. With the sum $W(\ell)$ of the $\ell$ smallest weights in $S^\star$, the
condition reads $c \ge (\ell/k)\,(W(\ell)/W(k))^{-\theta}$ for $\ell = 1, \dots, k$, as in the
paper; the case $\ell = k$ is implied by $c \ge 1$.

## Checking only sets of size $k$

Lemma 1 (3) of the paper states that for a submodular function the inequality of monotonic sharpness
only needs to be checked for sets of size exactly $k$: adding elements outside $S^\star$ to $S$
keeps $S^\star \setminus S$ and decreases the marginal values. This needs enough elements outside
$S^\star$.

```{prf:lemma} Sets of size $k$ suffice
:label: lem-greedy-submodular-sharpness-size-k
:nonumber:

Let $f$ be submodular and $|V \setminus S^\star| \ge k$. If every $S \subseteq V$ with $|S| = k$
satisfies the inequality of monotonic sharpness, then $f$ is $(c, \theta)$-monotonic sharp with
respect to $S^\star$.
```

A set $S$ with $|S| \lt k$ is padded with $k - |S|$ elements of $V \setminus (S \cup S^\star)$,
which exist since $|V \setminus S^\star| \ge k$. The missing part stays the same, and by
submodularity the marginal values at the padded set are smaller.

```{prf:proposition} Without room outside $S^\star$
:label: prop-greedy-submodular-sharpness-size-k-counterexample
:nonumber:

Let $V = \{0, 1\}$, $k = 2$, $f(S) = \min(|S|, 1)$ and $S^\star = V$. Every set of size $2$
satisfies the inequality of monotonic sharpness for all parameters, but $f$ is not
$(c, \theta)$-monotonic sharp with respect to $S^\star$ for any $c \ge 1$ and $\theta \gt 0$.
```

The only set of size $2$ is $S^\star$ itself, while $S = \{0\}$ has the missing element $1$ with
marginal value $0$ against the bound $(1/(2c))^{1/\theta} > 0$.

The same gap affects the coverage function of Proposition 4, the instance on which greedy attains
exactly $1 - 1/e$. There $V \setminus S^\star = \{A_1, \dots, A_{k-1}\}$ has only $k - 1$ elements.

```{prf:proposition} The coverage function for $k = 2$
:label: prop-greedy-submodular-sharpness-coverage
:nonumber:

Let $k = 2$, $V = \{A_1, B_1, B_2\}$ with $A_1 = \{x \in \{1, 2\}^2 : x_1 = 1\}$ and
$B_j = \{x : x_2 = j\}$, and $f(S) = |\bigcup_{U \in S} U|$. The optimal solution
$S^\star = \{B_1, B_2\}$ is unique, and if $f$ is $(c, \theta)$-monotonic sharp with respect to it,
then $c \ge 2^\theta$.
```

At $S = \{A_1\}$ both missing sets $B_1$ and $B_2$ have marginal value $1$, against the bound
$(2/(2c))^{1/\theta} \cdot 4$.

:::{admonition} Errata
:class: warning
- **Lemma 1 (3).** Checking only sets of size $k$ is not enough in general: in the example above
  every set of size $k$ passes for all parameters, but no parameters $c \ge 1$, $\theta \gt 0$ work.
  The reduction holds when $|V \setminus S^\star| \ge k$.
- **Proposition 4.** The region of Proposition 4 misses the constraint from
  $S = \{A_1, \dots, A_{k-1}\}$, a set of size $k - 1$ with
  $\sum_{e \in S^\star} f_S(e) = k(k-1)^{k-1} = ((k-1)/k)^{k-1} f(S^\star)$, which requires
  $((k-1)/k)^{k-1} \ge (1/c)^{1/\theta}$. In particular the coverage function is not
  $(1, \theta)$-monotonic sharp for any $\theta \gt 0$, contrary to the claim that it is
  $(1, 1/k)$-sharp; for $k = 2$ the region of Proposition 4 contains $(1, 1/2)$, while sharpness
  requires $c \ge 2^\theta$. The conclusion of Observation 4 is not affected.
:::

:::{admonition} Stronger than the paper
:class: tip

- **Theorems 2 and 4.** The guarantees under dynamic sharpness hold for every $k$
  ([](#thm-greedy-submodular-sharpness-dynamic-monotonic),
  [](#thm-greedy-submodular-sharpness-dynamic-submodular)); the paper proves them for
  sufficiently large $k$.
- **Theorem 3.** The guarantee holds for every monotone function and every set
  $S^\star \subseteq V$ that satisfies the sharpness inequality
  ([](#thm-greedy-submodular-sharpness-submodular)). Submodularity and the optimality of
  $S^\star$, which the paper assumes, are not needed.
:::

:::{note}
**Differences from the paper.**
- Set functions are defined on all finite subsets of a type, and the problem is over the subsets of
  a finite ground set $V$. Instead of nonnegativity and $f(\emptyset) = 0$ only $f(\emptyset) \ge 0$
  is assumed, and monotonicity gives $f \ge 0$.
- The parameter $\theta$ ranges over $(0, 1]$, since the guarantee is not defined at $\theta = 0$.
  Submodular sharpness is required only for sets with $f(S) \lt f(S^\star)$; for the other sets the
  paper's inequality involves a power of a nonpositive number.
- Theorem 3 holds for every monotone function and every set $S^\star \subseteq V$ that satisfies the
  sharpness inequality; submodularity and the optimality of $S^\star$ are not needed.
- In the proof of Theorem 1 the paper applies the monotonicity of $h$ on the interval where $h$
  increases to $a_{i-1}$, which may lie beyond it. The formal proof treats this case separately.
- Corollary 1 is proved directly from the case $\theta = 0$ of the recursion. The paper argues by
  taking limits $c \to 1$ and $\theta \to 0$ in the guarantee of Theorem 1, where $\theta = 0$ is
  not allowed.
- Theorems 2 and 4 hold for every $k$. The paper shows that the comparison values lie in the range
  where the step map increases only for sufficiently large $k$; the bound $G_j \ge 1 - j/k$ makes
  this unnecessary. Dynamic sharpness is required for $|S| \lt k$, where the parameters
  $c_0, \dots, c_{k-1}$ and $\theta_0, \dots, \theta_{k-1}$ are defined.
- Proposition 2 is stated as a condition on all subsets of $S^\star$; the minimum over subsets of
  size $\ell$ is the sum $W(\ell)$ of the paper. Proposition 1 is replaced by the monotonicity of
  the guarantee in its parameters.
:::

## Coverage

This entry covers Definitions 1 to 4, Theorems 1 to 4, Observation 1, Corollary 1, Lemmas 1 and 2,
and Proposition 2, with Lemma 1 (3) and Proposition 4 corrected by counterexamples. Proposition 1 is
covered by the monotonicity of the guarantee. Not covered are the concave-over-modular functions of
Proposition 3, Observations 2 to 4, the experiments, and approximate sharpness (Theorem 5). The
proof of Theorem 5 starts its induction at a comparison value $b_0 \gt 0 = f(\emptyset)$ when
$\delta \gt 0$, and the recursion it derives does not imply the bound: for $\delta = 1/2$, $c = 1$,
$k = 2$ and $\theta = 1/10$ the recursion allows $f(S_2) \approx 0.636\,f(S^\star)$, below the
claimed $0.666\,f(S^\star)$.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/GreedySharp/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/greedy-submodular-sharpness.md
```
