---
title: "Common information and unique disjointness [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/common-information-unique-disjointness.md
```

:::{note}
This entry formalizes results of the paper *Common information and unique disjointness* by Gábor
Braun and Sebastian Pokutta [@braun2013common; @braun2016common]: the bound on the entropy of a
bit by the Hellinger distance (Lemma 2.4), the cut-and-paste property of nonnegative
factorizations (Lemma 3.5), the lower bound on the common information of the matrices with the
pattern of unique disjointness (Theorem 4.1), the nonnegative rank of the shifts of the unique
disjointness matrix (Theorem 4.4), the resulting bound for approximations of the correlation
polytope (Theorem 4.5), the robustness of these bounds under the removal of rows and columns
(Section 5: a bound for arbitrary submatrices, from which Lemma 5.8 and Corollaries 5.3, 5.7
and 5.10 to 5.13 are derived, and Theorems 5.2 and 5.6), and the information-theoretic fooling
set method with its application to shifts and to the cube (Lemma 2.5, Corollaries 6.1, 6.3 and
6.4). Numbers refer to revision 5 of the full version, ECCC report TR13-056.
:::

:::{admonition} Errata
:class: warning

**Theorem 4.5.** The theorem states $\operatorname{xc}(P, \rho Q) = 2^{n/8\rho}$ for
$P = \operatorname{COR}(n)$ and the relaxation $Q = Q(n)$. This cannot hold as an equality: the
right side is in general not an integer. The argument gives a lower bound, with a loss of one:
Theorem 2.7 bounds the extension complexity of a pair from below by the nonnegative rank of its
slack matrix minus one, and $Q$ is not a polytope. The loss cannot be dropped. For $n = 1$ the
pair is $[0, 1] \subseteq (-\infty, \rho]$, with extension complexity $1$, which is less than
$2^{1/(8\rho)}$ for every $\rho \ge 1$. What is proved, and formalized, is
$\operatorname{xc}(P, \rho Q) \ge 2^{n/(8\rho)} - 1$, and the consequences for CLIQUE in the
theorem are lower bounds of this form.

**Theorem 5.6.** The theorem states, for a submatrix $S$ of a nonnegative matrix $M$ and a
condition $Z$ with an event $Z_{\mathrm{event}}$, the inequality (14),

$$
\begin{aligned}
P[A, B \in S \mid Z_{\mathrm{event}}]\, C[S \mid Z, I] \ge{} & C[M \mid Z]
  - P[A \notin S \mid Z_{\mathrm{event}}]\, H[A \mid Z] \\
  & - P[B \notin S \mid Z_{\mathrm{event}}]\, H[B \mid Z] - \log 3 .
\end{aligned}
$$

This is false. Let $M$ be the diagonal matrix with one entry $\frac{3}{4}$ and $2048$ entries
$\frac{1}{8192}$, let $S$ consist of the entry $\frac{3}{4}$, and let there be no condition.
Then the left-hand side is $0$, while the right-hand side is
$H[A] - \frac{1}{4} H[A] - \frac{1}{4} H[B] - \log 3 = \frac{1}{2} H[A] - \log 3$ with
$H[A] \ge \frac{13}{4}$ bits, which is positive
([](#prop-common-information-unique-disjointness-removal-printed-fails)). In the proof, the
information of the glued seed given that the row lies outside $S$ is $H[A \mid Z, A \notin S]$,
the entropy of the row conditioned on this event, and it is bounded by $H[A \mid Z]$; the
entropy given an event can be much larger than the entropy. The correct term is
$P[A \notin S]\, H[A \mid Z, A \notin S]$, which is at most $P[A \notin S]$ times the
logarithm of the number of the removed rows, and likewise for the columns. This form is
formalized ([](#thm-common-information-unique-disjointness-removal-general)). Corollaries 5.7
and 5.10 are not affected: their proofs bound the entropies by $n$ and by
$\log \binom{n}{k}$, which are bounds for the logarithms of the numbers of rows and columns.
(The proof of Corollary 5.7 evaluates $H[A \mid D = 0, C]$ as $n$; it is $n/2$.) In this entry
both corollaries are derived differently, with better constants.

**Theorem 5.2 and Corollary 5.3.** Theorem 5.2 is stated for a condition $Z$ and a random
submatrix $S$ with $P[S = s]$ proportional to the sum of the entries of $s$. Its proof compares
$I[A, B; \Pi \mid Z]$ with $I[A, B; \Pi \mid Z, S]$, and the second is the expectation of the
informations for the distribution of $S$ given the event of $Z$, in which $P[S = s]$ is
proportional to the weight of $s$ under the condition. For a condition without an event the two
distributions agree. With an event the printed statement can fail: for the diagonal matrix
with one entry $\frac{3}{4}$ and eight entries $\frac{1}{32}$, the event that the row is not
the first one, and the four blocks into which the first row and the first column divide the
matrix, the expectation for the printed distribution is $\frac{1}{4} \cdot 3$ bits, while
$C[M \mid Z] + \log \gamma = 3 - 2$ bits. Corollary 5.3 applies the theorem with the condition
$D = 0, C$, which has an event, and with the printed distribution, so the proof does not
establish it as stated. Theorem 5.2 is formalized for the distribution given the event
([](#thm-common-information-unique-disjointness-random-general)), and Corollary 5.3 for the
uniform distribution
([](#cor-common-information-unique-disjointness-random-submatrices-uniform)).

**Lemma 5.8 and Corollaries 5.10, 5.11 and 5.13.** The four statements are for
$0 \lt \epsilon \le 1$ and sets of size $k = n/4 + O(n^{1 - \epsilon})$, with an error term
$O(n^{1 - \epsilon})$ in the exponent. The proof of Lemma 5.8 ends with
$n + O(\log n) - n\,(1 - 1/(8\rho) + O(n^{-\epsilon})) = n/(8\rho) - O(n^{1 - \epsilon})$, where
$O(\log n)$ stands for a term $-\log n - O(1)$ from the estimate of a multinomial coefficient.
For $\epsilon = 1$ this is $n/(8\rho) - O(\log n)$ and not $n/(8\rho) - O(1)$. So the proof
gives the statements for $0 \lt \epsilon \lt 1$, the range in which Corollary 5.10 is quoted
in [@braun2016average], and for $\epsilon = 1$ with the error term $O(\log n)$. The formal
statements have the explicit error term $(4k - n)^2/n + \ln((n + 1)(2k + 1))$ nats
([](#lem-common-information-unique-disjointness-near-quarter)).

**Corollary 6.4.** The corollary is stated for a combinatorial $n$-cube $P$: every
$\rho$-approximate extended formulation of $P$ with $\rho - 1 = (4n)^{-2}$ has size at least
$\sqrt{2}\, n$. This fails for $n = 3$. Let $T$ be the tetrahedron with the vertices
$(1,1,1)$, $(1,-1,-1)$, $(-1,1,-1)$, $(-1,-1,1)$, and let
$P = T \cap \{x : |x_1| \le 1 - \varepsilon\}$ with $\varepsilon = 1/145$, which cuts off two
opposite edges of $T$. Then $P$ has eight vertices and six facets, all of them quadrilaterals,
and is a combinatorial $3$-cube. For $\rho = 1 + 1/144$ one has $\rho\,(1 - \varepsilon) = 1$,
so $P \subseteq T \subseteq \rho P$, and $T$ has four facets, fewer than
$3 \sqrt{2} \approx 4.24$. A dilate depends on the position of the origin and on the shape of the
polytope, not only on its faces. The title of the corollary and its proof are about the cube
$[0, 1]^n$, and for this cube the statement is correct.

The proof applies Corollary 6.3 to the $(\rho - 1)$-shift of the slack matrix of $[0, 1]^n$,
with $\delta_- = \delta_+ = 1$. But the slack matrix of the pair $(P, \rho P)$ is
$S_{ij} + (\rho - 1)\, b_i$ with the right-hand sides $b_i$ of the inequalities (Section 2.2),
and for $[0, 1]^n$ the inequalities $x_i \ge 0$ have right-hand side zero. Only the rows of the
inequalities $x_i \le 1$ are shifted, so the matrix is not a $(\rho - 1)$-shift and Corollary
6.3 does not apply as stated. Its proof does: the estimate holds when the rows are shifted by
different amounts between $0$ and $\rho - 1$
([](#cor-common-information-unique-disjointness-fooling-row-shift)). With this form Corollary
6.4 is formalized for $[0, 1]^n$, for all $\rho - 1 \le 1/(4(2n-1)^2)$.
:::

The unique disjointness matrix has a row and a column for every subset of
$[n] = \{1, \dots, n\}$. Its entry at $(a, b)$ is $1$ if $a$ and $b$ are disjoint and $0$ if they
have exactly one common element; the other entries are not prescribed. Every nonnegative matrix
with this pattern has exponential nonnegative rank, and this is the source of the lower bounds
for the correlation, cut, stable set and traveling salesman polytopes in the entry
[Exponential lower bounds for polytopes in combinatorial optimization](../exponential-lower-bounds-polytopes/index.md).

Approximation needs more. The slack matrix of the correlation polytope inside the dilate by
$\rho$ of its relaxation has the entries $\rho$ and $\rho - 1$ in place of $1$ and $0$. For
$\rho > 1$ all its entries are positive, so no bound that looks only at the zero pattern applies.
Braun, Fiorini, Pokutta and Steurer [@braun2015approximation] proved that the nonnegative rank of
such a shift still grows faster than every polynomial for $\rho = O(n^{1/2 - \epsilon})$, and
Braverman and Moitra [@braverman2013information] reached $\rho = O(n^{1 - \epsilon})$ with an
argument from information complexity, which matches the hardness of approximating the maximum
clique [@hastad1999clique].

The paper recasts and sharpens the argument through *common information*
[@wyner1975common]. A nonnegative factorization of a matrix $M$ makes the random row $A$ and
the random column $B$ of $M$ independent given the index $\Pi$ of the term of the factorization,
the *seed*. The information $I[A, B; \Pi \mid Z]$ that a seed has about the row and the column,
given a condition $Z$, is at most the logarithm of the number of terms, so a lower bound on it
for all seeds is a lower bound on the nonnegative rank. Seeds, conditions, the common
information $C[M \mid Z]$ and its bound by $\ln \operatorname{rank}_+ M$ are defined and proved
in the entry [Extended formulations: the core](../extended-formulations-core/index.md), together
with the calculus of entropy and mutual information for finite probability spaces. This entry
adds what is special to unique disjointness: the condition, the reduction to one element of the
ground set by the direct sum property, and the bound for one element through the Hellinger
distance. The result is the bound $\operatorname{rank}_+ M \ge 2^{n/(8\rho)}$ for the shifts.
The same two tools, the entropy bound through the Hellinger distance and cut and paste, also
give a quantitative form of the fooling set method, which survives small shifts of the matrix.

Entropies and mutual informations are in nats here, as in the core, and $\ln$ is the natural
logarithm. The paper works in bits, so its bounds appear with a factor $\ln 2$.

## The entropy of a bit and the Hellinger distance

```{prf:theorem} Lin's inequality
:label: thm-common-information-unique-disjointness-lin
:nonumber:

For $0 \le p \le 1$ the entropy $h(p) = -p \ln p - (1 - p) \ln (1 - p)$ of a coin with bias $p$
satisfies

$$
h(p) \le 2 \ln 2 \, \sqrt{p (1 - p)} .
$$
```

This is Theorem 8 of @lin1991divergence; in bits the factor $\ln 2$ disappears. Equality holds
at $p = 0$, $p = 1/2$ and $p = 1$. For the proof let
$\psi(p) = 2 \ln 2 \sqrt{p(1 - p)} - h(p)$. It is symmetric about $1/2$, vanishes at $0$ and
$1/2$, and for $s = \sqrt{p(1 - p)}$

$$
\psi''(p) = \frac{1}{s^2} \Bigl(1 - \frac{\ln 2}{2 s}\Bigr) .
$$

Let $p_0 \lt 1/2$ be the point with $s = \ln 2 / 2$. On $[p_0, 1/2]$ the function $\psi$ is
convex with $\psi'(1/2) = 0$, so it decreases to $\psi(1/2) = 0$ and is nonnegative. On
$[0, p_0]$ it is concave, so it is at least the smaller of $\psi(0) = 0$ and $\psi(p_0) \ge 0$.
The proofs below use the homogeneous form: for $q_0, q_1 \ge 0$,

$$
q_0 \ln \frac{q_0 + q_1}{q_0} + q_1 \ln \frac{q_0 + q_1}{q_1} \le 2 \ln 2 \, \sqrt{q_0 q_1} .
$$

```{prf:definition} Squared Hellinger distance
:label: def-common-information-unique-disjointness-hellinger
:enumerator: 2.3

The *squared Hellinger distance* of two distributions $\mu$ and $\nu$ on a finite set is

$$
h^2(\mu; \nu) = 1 - \sum_{\pi} \sqrt{\mu(\pi)\, \nu(\pi)} .
$$
```

For distributions this is $\frac{1}{2} \sum_\pi (\sqrt{\mu(\pi)} - \sqrt{\nu(\pi)})^2$, half of
the squared Euclidean distance of the square roots.

```{prf:lemma} The entropy of a bit
:label: lem-common-information-unique-disjointness-entropy-hellinger
:enumerator: 2.4

Let $S$ be a random bit and $Y$ a random variable with finitely many values. Then

$$
H[S \mid Y] \le 2 \ln 2 \sum_{k} \sqrt{P[S = 0, Y = k] \; P[S = 1, Y = k]} .
$$
```

The left side is the sum over $k$ of the left side of the homogeneous form of Lin's inequality
for $q_s = P[S = s, Y = k]$. The sum on the right equals
$\sqrt{P[S = 0]\, P[S = 1]}\, (1 - h^2(Y_0; Y_1))$, where $Y_s$ is the distribution of $Y$ given
$S = s$; this is the form of the lemma in the paper. For a uniform bit it gives the second
statement of the lemma:

```{prf:lemma} Mutual information and Hellinger distance
:label: lem-common-information-unique-disjointness-mutual-info-hellinger
:enumerator: 2.4

Let $S$ be a uniform random bit and $Y$ a random variable with finitely many values, and let
$Y_0$ and $Y_1$ be the distributions of $Y$ given $S = 0$ and given $S = 1$. Then

$$
I[S; Y] \ge \ln 2 \cdot h^2(Y_0; Y_1) .
$$
```

Indeed $I[S; Y] = H[S] - H[S \mid Y]$ with $H[S] = \ln 2$, and the bound of the previous lemma
is $\ln 2 \, (1 - h^2(Y_0; Y_1))$ for a uniform bit.

## Cut and paste

```{prf:lemma} Cut and paste
:label: lem-common-information-unique-disjointness-cut-and-paste
:enumerator: 3.5

Let $M = TU$ be a nonnegative factorization with finitely many terms. For rows $a_1$, $a_2$ and
columns $b_1$, $b_2$,

$$
\sum_{k} \sqrt{T_{a_1 k} U_{k b_1}\, T_{a_2 k} U_{k b_2}}
  = \sum_{k} \sqrt{T_{a_1 k} U_{k b_2}\, T_{a_2 k} U_{k b_1}}
  \le \sqrt{M_{a_1 b_2}\, M_{a_2 b_1}} .
$$

If $M_{a_1 b_1}$ and $M_{a_2 b_2}$ are positive, then the distributions
$\Pi_{ab}(k) = T_{ak} U_{kb} / M_{ab}$ of the seed given the row $a$ and the column $b$ satisfy

$$
h^2(\Pi_{a_1 b_1}; \Pi_{a_2 b_2}) \ge
  1 - \sqrt{\frac{M_{a_1 b_2}\, M_{a_2 b_1}}{M_{a_1 b_1}\, M_{a_2 b_2}}} .
$$
```

The two sums have the same terms, because the product under the square root does not see which
row is paired with which column. This is the place where the product structure of a seed is
used: a rank-one term cannot tell the pairs $(a_1, b_1)$, $(a_2, b_2)$ from the pairs
$(a_1, b_2)$, $(a_2, b_1)$. The inequality is the Cauchy–Schwarz inequality, and the second
display is the first one divided by $\sqrt{M_{a_1 b_1} M_{a_2 b_2}}$.

## The condition

Let $A$ and $B$ be the random row and the random column of $M$, two subsets of $[n]$. The paper
adds $n$ fair coins $C_1, \dots, C_n$, independent of $(A, B)$, and lets $D_i$ be the indicator of
$i \in A$ if $C_i$ shows heads and the indicator of $i \in B$ if $C_i$ shows tails. The condition
is the event $D = 0$ together with the random variable $C$: the coins decide for every element
whether it is forbidden in the row or in the column. In the core a condition is given by its
conditional probabilities given the row and the column, up to a common factor.

```{prf:definition} The condition of unique disjointness
:label: def-common-information-unique-disjointness-condition
:nonumber:

The values of the condition are the subsets $c \subseteq [n]$, the sets of the elements whose
coin shows heads. The weight of $c$ given the row $a$ and the column $b$ is

$$
\omega_c(a, b) = \begin{cases} 1 & \text{if } a \cap c = \emptyset \text{ and } b \subseteq c, \\
  0 & \text{otherwise.} \end{cases}
$$
```

A triple $(a, b, c)$ of weight one has $a \cap b = \emptyset$, so $M_{ab} = 1$ there for a
matrix with the pattern of unique disjointness. Hence under the condition the triple $(A, B, C)$
is uniform on the $4^n$ triples of weight one: for every element $i$ independently, the coin is
heads or tails, the forbidden set does not contain $i$, and the other set contains it or not.

## The common information of unique disjointness

```{prf:theorem} Common information of unique disjointness
:label: thm-common-information-unique-disjointness-common-info
:enumerator: 4.1

Let $M$ be a nonnegative matrix whose rows and columns are the subsets of $[n]$, with

$$
M_{ab} = \begin{cases} 1 & \text{if } a \cap b = \emptyset, \\
  1 - \varepsilon & \text{if } |a \cap b| = 1, \end{cases}
$$

and arbitrary nonnegative entries elsewhere. Then the common information of $M$ given the
condition of unique disjointness satisfies

$$
C[M \mid D = 0, C] \ge \ln 2 \cdot \frac{\varepsilon n}{8},
$$

which is $\varepsilon n / 8$ bits.
```

The proof bounds $I[A, B; \Pi \mid D = 0, C]$ for the seed $\Pi$ of an arbitrary nonnegative
factorization $M = TU$, in three steps.

*One element at a time.* Let $A_j$ and $B_j$ be the indicators of $j \in A$ and $j \in B$. Under
the condition the pairs $(A_j, B_j)$ are independent given $C$, so the direct sum property of
the core gives

$$
I[A, B; \Pi \mid D = 0, C] \ge \sum_{j = 1}^{n} I[A_j, B_j; \Pi \mid D = 0, C] .
$$

*The law of one element.* Fix $j$ and write $c'$ for the coins of the other elements. Let
$\tau_s(c', k)$ be the sum of $T_{ak}$ over the rows $a$ that avoid the heads of $c'$ and have
$A_j = s$, and $\upsilon_t(c', k)$ the sum of $U_{kb}$ over the columns $b$ that avoid the tails
of $c'$ and have $B_j = t$. If $C_j$ shows heads, then $A_j = 0$, and the probability of
$B_j = t$, $\Pi = k$ and the coins is $\tau_0 \upsilon_t / 4^n$. If $C_j$ shows tails, then
$B_j = 0$, and the probability of $A_j = s$, $\Pi = k$ and the coins is
$\tau_s \upsilon_0 / 4^n$. Since the rows and columns in these sums are disjoint outside of $j$,
the pattern of $M$ gives, with $N = 2^{n - 1}$,

$$
\sum_k \tau_0 \upsilon_0 = \sum_k \tau_0 \upsilon_1 = \sum_k \tau_1 \upsilon_0 = N, \qquad
\sum_k \tau_1 \upsilon_1 = (1 - \varepsilon) N .
$$

*The bound for one element.* Given the coins, the pair $(A_j, B_j)$ is determined by the bit
$A_j \vee B_j$, which is uniform. The lemma on the entropy of a bit, applied given $\Pi$ and the
coins, yields

$$
I[A_j, B_j; \Pi \mid D = 0, C] \ge \ln 2 - \frac{2 \ln 2}{4^n} \sum_{c'} \sum_k
  \bigl(\sqrt{\tau_0 \upsilon_0 \cdot \tau_0 \upsilon_1}
    + \sqrt{\tau_0 \upsilon_0 \cdot \tau_1 \upsilon_0}\bigr) .
$$

Put $p = \sqrt{\tau_0 \upsilon_0}$, $q = \sqrt{\tau_0 \upsilon_1}$,
$r = \sqrt{\tau_1 \upsilon_0}$ and $t = \sqrt{\tau_1 \upsilon_1}$. Cut and paste is the identity
$q r = p t$. With it, $(q + r - 2p)^2 \ge 0$ reads
$4pq + 4pr \le q^2 + r^2 + 4p^2 + 2pt$, and summing over $k$ and using the Cauchy–Schwarz
inequality for $\sum_k pt$ gives

$$
4 \sum_k (pq + pr) \le 6N + 2N\sqrt{1 - \varepsilon} \le 8N - \varepsilon N .
$$

There are $2^{n-1}$ values of $c'$, so the double sum above is at most
$4^n (1 - \varepsilon/8)/2$ and $I[A_j, B_j; \Pi \mid D = 0, C] \ge \ln 2 \cdot \varepsilon / 8$.

In the paper the last step is phrased with the distributions $\Pi_{st}$ of the seed given
$A_j = s$ and $B_j = t$: the two terms are $h^2(\Pi_{00}; \Pi_{01})$ and
$h^2(\Pi_{00}; \Pi_{10})$, their sum is at least $\frac{1}{2} h^2(\Pi_{01}; \Pi_{10})$ by the
triangle inequality, and $h^2(\Pi_{01}; \Pi_{10}) \ge 1 - \sqrt{1 - \varepsilon}$ by cut and
paste. The inequality $(q + r - 2p)^2 \ge 0$ is the triangle inequality in this form.
Apart from the cut-and-paste property, which is stronger for seeds than for communication
protocols, the proof is the one of Bar-Yossef, Jayram, Kumar and Sivakumar
[@baryossef2004information] for the communication complexity of disjointness (Remark 4.2 of the
paper).

## Nonnegative rank and approximations of the correlation polytope

```{prf:theorem} Nonnegative rank of shifted unique disjointness
:label: thm-common-information-unique-disjointness-nonneg-rank
:enumerator: 4.4

Let $\rho > 0$ and let $M$ be a nonnegative matrix whose rows and columns are the subsets of
$[n]$, with $M_{ab} = \rho$ if $a \cap b = \emptyset$ and $M_{ab} = \rho - 1$ if
$|a \cap b| = 1$. Then

$$
\operatorname{rank}_+ M \ge 2^{n / (8\rho)} .
$$
```

The matrix $M / \rho$ has the pattern of Theorem 4.1 with $\varepsilon = 1/\rho$, and it has the
same nonnegative rank as $M$. By the core the common information given any condition is at most
$\ln \operatorname{rank}_+$, so $\ln \operatorname{rank}_+ M \ge \ln 2 \cdot n / (8 \rho)$.

The correlation polytope $\operatorname{COR}(n)$ is the convex hull of the matrices $b b^\top$
for $b \in \{0, 1\}^n$, and $Q(n)$ is the polyhedron of the matrices $x$ with
$\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle \le 1$ for all $a \in \{0, 1\}^n$; both
are defined in the entry on exponential lower bounds. The extension complexity
$\operatorname{xc}(P, Q)$ of a pair is the least extension complexity of a set between $P$ and
$Q$.

```{prf:theorem} Approximations of the correlation polytope
:label: thm-common-information-unique-disjointness-cor-dilate
:enumerator: 4.5

For $\rho \ge 1$,

$$
\operatorname{xc}\bigl(\operatorname{COR}(n), \rho\, Q(n)\bigr) \ge 2^{n / (8\rho)} - 1 .
$$
```

The slack of the vertex $b b^\top$ in the inequality of $a$ of the dilate $\rho\, Q(n)$ is
$(1 - |a \cap b|)^2 + \rho - 1$, which is $\rho$ for disjoint sets and $\rho - 1$ for sets with
one common element. By the factorization theorem for pairs of the core, the extension complexity
of the pair is the LP rank of this slack matrix, which is at least the nonnegative rank minus
one. A set between $\operatorname{COR}(n)$ and $\rho\, Q(n)$ is a relaxation of the correlation
polytope on which every function $\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle$ is at
most $\rho$, while its maximum on the polytope is $1$ for $a \ne 0$. For $\rho = n^{1 - \epsilon}$
the bound is $2^{n^{\epsilon}/8} - 1$. In @braun2015approximation this pair is the source of the
bounds for linear programs that approximate the maximum clique problem; the encoding of that
problem is not part of this entry.

## Robustness: submatrices of unique disjointness

Section 5 of the paper shows that the bound on the nonnegative rank is robust: it survives the
removal of rows and columns. The formal development of this section starts from one statement
for an arbitrary submatrix, which is not in the paper in this form. It measures what is left of
the matrix by a probability. Recall that under the condition the triple $(A, B, C)$ is uniform
on $4^n$ triples.

```{prf:definition} The mass of two families
:label: def-common-information-unique-disjointness-udisj-mass
:nonumber:

For a family $\mathcal{A}$ of row sets and a family $\mathcal{B}$ of column sets, the *mass*
$p(\mathcal{A}, \mathcal{B})$ is the probability of $A \in \mathcal{A}$ and $B \in \mathcal{B}$
under the condition of unique disjointness:

$$
p(\mathcal{A}, \mathcal{B}) = \sum_{\substack{a \in \mathcal{A},\ b \in \mathcal{B} \\
  a \cap b = \emptyset}} 2^{-(n + |a| + |b|)} .
$$
```

```{prf:proposition} The mass as a probability
:label: prop-common-information-unique-disjointness-udisj-mass-spec
:nonumber:

The number of the triples $(a, b, c)$ with $a \in \mathcal{A}$, $b \in \mathcal{B}$,
$a \cap c = \emptyset$ and $b \subseteq c$ is $4^n\, p(\mathcal{A}, \mathcal{B})$. The mass of
the families of all subsets is $1$.
```

For disjoint sets $a$ and $b$ there are $2^{n - |a| - |b|}$ sets $c$ with $b \subseteq c$ and
$a \cap c = \emptyset$, and for intersecting sets there is none.

```{prf:theorem} Common information of submatrices of unique disjointness
:label: thm-common-information-unique-disjointness-common-info-submatrix
:nonumber:

Let $\mathcal{A}$ and $\mathcal{B}$ be families of subsets of $[n]$ with
$p(\mathcal{A}, \mathcal{B}) \gt 0$, let $\varepsilon \le 1$, and let $M$ be a nonnegative matrix
with the rows $\mathcal{A}$ and the columns $\mathcal{B}$, with $M_{ab} = 1$ if
$a \cap b = \emptyset$ and $M_{ab} = 1 - \varepsilon$ if $|a \cap b| = 1$. Then

$$
C[M \mid D = 0, C] \ge \ln 2 \cdot \frac{\varepsilon n}{8} + \ln p(\mathcal{A}, \mathcal{B}) .
$$
```

```{prf:theorem} Nonnegative rank of submatrices of shifted unique disjointness
:label: thm-common-information-unique-disjointness-nonneg-rank-submatrix
:nonumber:

Let $\rho \ge 1$, let $\mathcal{A}$ and $\mathcal{B}$ be families of subsets of $[n]$, and let
$M$ be a nonnegative matrix with the rows $\mathcal{A}$ and the columns $\mathcal{B}$, with
$M_{ab} = \rho$ if $a \cap b = \emptyset$ and $M_{ab} = \rho - 1$ if $|a \cap b| = 1$. Then

$$
\operatorname{rank}_+ M \ge p(\mathcal{A}, \mathcal{B}) \cdot 2^{n / (8\rho)} .
$$
```

For the families of all subsets these are Theorems 4.1 and 4.4. The second statement follows
from the first as Theorem 4.4 follows from Theorem 4.1. The proof of the first follows the
proof of Theorem 4.1, with two changes.

*Subadditivity in place of the direct sum.* On a submatrix the pairs $(A_j, B_j)$ are no longer
independent given the coins. Instead, the entropy of a tuple is at most the sum of the entropies
of its components, so for every seed

$$
I[A, B; \Pi \mid D = 0, C] \ge H[A, B \mid D = 0, C]
  - \sum_{j=1}^{n} H[A_j, B_j \mid D = 0, C, \Pi] .
$$

This is inequality (15) of the paper, from its proof of Lemma 5.8. Under the condition the
triple $(A, B, C)$ is uniform on $N = 4^n p(\mathcal{A}, \mathcal{B})$ triples, and $C$ has at
most $2^n$ values, so

$$
H[A, B \mid D = 0, C] \ge \ln N - n \ln 2 = \ln p(\mathcal{A}, \mathcal{B}) + n \ln 2 .
$$

*One element, with weights.* Fix $j$, and define $\tau_s(c', k)$ and $\upsilon_t(c', k)$ as
before, with the sums over the rows of $\mathcal{A}$ and the columns of $\mathcal{B}$. Let
$R_s(c')$ be the number of the rows of $\mathcal{A}$ with $A_j = s$ that avoid the heads of
$c'$, and $Q_t(c')$ the number of the columns of $\mathcal{B}$ with $B_j = t$ that avoid its
tails. The pattern of $M$ now gives

$$
\sum_k \tau_s \upsilon_t = R_s Q_t \quad \text{for } (s, t) \ne (1, 1), \qquad
\sum_k \tau_1 \upsilon_1 = (1 - \varepsilon)\, R_1 Q_1 ,
$$

and $\sum_{c'} (2 R_0 Q_0 + R_0 Q_1 + R_1 Q_0) = N$. With $p, q, r, t$ as before, the
Cauchy–Schwarz inequality and $qr = pt$ give

$$
\begin{aligned}
\Bigl(\sum_k pt\Bigr)^2 &\le (1 - \varepsilon)\, R_0 Q_1 \cdot R_1 Q_0, \\
\Bigl(\sum_k p (q + r)\Bigr)^2 &\le R_0 Q_0 \Bigl(R_0 Q_1 + R_1 Q_0 + 2 \sum_k pt\Bigr) ,
\end{aligned}
$$

and from these, by the inequality of the arithmetic and the geometric mean,

$$
\sum_k (pq + pr) \le \Bigl(1 - \frac{\varepsilon}{8}\Bigr)\,
  \frac{2 R_0 Q_0 + R_0 Q_1 + R_1 Q_0}{2} .
$$

By the lemma on the entropy of a bit, $H[A_j, B_j \mid D = 0, C, \Pi]$ is at most
$2 \ln 2 / N$ times the sum of the left-hand sides over $c'$. So

$$
H[A_j, B_j \mid D = 0, C, \Pi] \le \ln 2 \cdot \Bigl(1 - \frac{\varepsilon}{8}\Bigr)
$$

for every $j$, whatever the families are. Together,
$I[A, B; \Pi \mid D = 0, C] \ge \ln p(\mathcal{A}, \mathcal{B}) + \ln 2 \cdot \varepsilon n / 8$.

The paper has the estimate for one element as Lemma 5.1, for a pair of bits with an arbitrary
distribution, and uses it for the rows and columns of a fixed size. The formal version keeps the
sums over the coins $c'$ of the other elements apart, where the four sums are products
$R_s Q_t$; then no computation with the distribution of $(A_j, B_j)$ is needed, and the bound
does not depend on the families.

## Robustness: the removal of rows and columns

The statements of the paper on the removal of rows and columns follow by estimating the mass.
Under the condition a set $a$ is the row set with probability $3^{n - |a|} / 4^n$, and the
same holds for the column set: there are $3^{n - |a|}$ pairs $(b, c)$ with $b \subseteq c$ and
$a \cap c = \emptyset$. This depends only on the size of $a$.

```{prf:proposition} The mass after a homogeneous removal
:label: prop-common-information-unique-disjointness-mass-homogeneous
:nonumber:

Let $\mathcal{A}$ and $\mathcal{B}$ be families of subsets of $[n]$ such that, for every $k$, at
most an $\alpha$-fraction of the sets with $k$ elements is missing in $\mathcal{A}$ and at most
a $\beta$-fraction is missing in $\mathcal{B}$. Then
$p(\mathcal{A}, \mathcal{B}) \ge 1 - \alpha - \beta$.
```

The row set lies outside $\mathcal{A}$ with probability at most
$\alpha \sum_k \binom{n}{k} 3^{n-k} / 4^n = \alpha$, and the column set lies outside
$\mathcal{B}$ with probability at most $\beta$.

```{prf:theorem} Homogeneous removal of rows and columns
:label: thm-common-information-unique-disjointness-removal-homogeneous
:nonumber:

Let $\rho \ge 1$, and let $M$ be a nonnegative matrix with the rows $\mathcal{A}$ and the
columns $\mathcal{B}$ as in the proposition, with $M_{ab} = \rho$ if $a \cap b = \emptyset$ and
$M_{ab} = \rho - 1$ if $|a \cap b| = 1$. Then

$$
\operatorname{rank}_+ M \ge (1 - \alpha - \beta) \cdot 2^{n / (8\rho)} .
$$
```

```{prf:corollary} Homogeneous removal of rows and columns, as in the paper
:label: cor-common-information-unique-disjointness-removal-homogeneous-printed
:enumerator: 5.7

In the same situation, for $0 \le \alpha, \beta \lt 1$,

$$
\operatorname{rank}_+ M \ge \frac{1}{3} \cdot 2^{(1/(8\rho) - (\alpha + \beta))\, n} .
$$
```

This is the bound of the paper, $2^{(1/(8\rho) - (\alpha + \beta)) n - \log 3}$. It follows from
the theorem: if $\alpha + \beta \le 2/3$, then $1 - \alpha - \beta \ge 1/3$; otherwise the
exponent is negative, the bound is below $1$, and $M$ is not zero, because the empty set is
among the rows and among the columns. The theorem shows that the removal costs at most the
factor $1 - \alpha - \beta$, and nothing in the exponent.

For random submatrices the paper states a bound on the expected nonnegative rank (Corollary
5.3). The bound for submatrices gives a statement for the average over a family.

```{prf:corollary} Families of submatrices
:label: cor-common-information-unique-disjointness-random-submatrices
:enumerator: 5.3

Let $\rho \ge 1$ and let $(\mathcal{A}_i, \mathcal{B}_i)$, $i = 1, \dots, m$, be pairs of
families of subsets of $[n]$ such that every pair of disjoint sets $(a, b)$ lies in
$\mathcal{A}_i \times \mathcal{B}_i$ for at least $\gamma m$ indices $i$. For every $i$ let
$M_i$ be a nonnegative matrix with the rows $\mathcal{A}_i$ and the columns $\mathcal{B}_i$,
with entries $\rho$ at disjoint pairs and $\rho - 1$ at pairs with exactly one common element.
Then

$$
\frac{1}{m} \sum_{i=1}^{m} \operatorname{rank}_+ M_i \ge \gamma \cdot 2^{n / (8\rho)} .
$$
```

The masses $p(\mathcal{A}_i, \mathcal{B}_i)$ add up to at least $\gamma m$, since every
disjoint pair is counted at least $\gamma m$ times and the probabilities of all pairs add up to
one. In the formal statement the ranks are bounded by natural numbers $r_i$ and the sum of the
$r_i$ is estimated. The case of the paper is the family of all submatrices with given numbers
of rows and columns.

```{prf:corollary} Random submatrices, uniform distribution
:label: cor-common-information-unique-disjointness-random-submatrices-uniform
:enumerator: 5.3

Let $\rho \ge 1$ and let $M$ be a nonnegative matrix whose rows and columns are the subsets of
$[n]$, with entries $\rho$ at disjoint pairs and $\rho - 1$ at pairs with exactly one common
element. Let $S$ be a submatrix of $M$ with $R$ rows and $C$ columns, chosen uniformly at
random among the $\binom{2^n}{R} \binom{2^n}{C}$ such submatrices. Then

$$
\mathbb{E}\bigl[ \operatorname{rank}_+ S \bigr] \ge \frac{R}{2^n} \cdot \frac{C}{2^n} \cdot
  2^{n / (8\rho)} .
$$
```

A set $a$ lies in $\binom{2^n - 1}{R - 1}$ of the families of $R$ row sets, which is the
fraction $R / 2^n$ of all of them, so every pair $(a, b)$ lies in the fraction
$\gamma = (R/2^n)(C/2^n)$ of the submatrices. For $R = 2^{(1 - \alpha) n}$ and
$C = 2^{(1 - \beta) n}$ this is $\gamma = 2^{-(\alpha + \beta) n}$, and the bound is
$2^{(1/(8\rho) - \alpha - \beta) n}$, the bound of Corollary 5.3. The distribution is the
uniform one, not the one of the paper; see the erratum on Theorem 5.2 and Corollary 5.3. In
the formal statement the numbers $R$ and $C$ are arbitrary, and the expectation is written as
a sum over all pairs of a family of $R$ row sets and a family of $C$ column sets.

The paper also notes how large a submatrix without any disjoint pair can be.

```{prf:proposition} Submatrices without disjoint pairs
:label: prop-common-information-unique-disjointness-no-disjoint-pairs
:enumerator: 5.5

If no set of $\mathcal{A}$ is disjoint from a set of $\mathcal{B}$, then
$|\mathcal{A}| \cdot |\mathcal{B}| \le 4^{n-1}$.
```

A set and its complement cannot lie in $\mathcal{A}$ and in $\mathcal{B}$, so
$|\mathcal{A}| + |\mathcal{B}| \le 2^n$. The sets that contain a fixed element, taken for both
families, attain the bound. Such a submatrix has mass zero.

The second topic of the section is the restriction to the sets of a fixed size $k$. Their mass
is the probability that $A$ and $B$ both have $k$ elements.

```{prf:proposition} The mass of the sets of a fixed size
:label: prop-common-information-unique-disjointness-mass-fixed-size
:nonumber:

Let $\mathcal{K}$ be the family of the subsets of $[n]$ with $k$ elements. Then

$$
p(\mathcal{K}, \mathcal{K}) = \binom{n}{k} \binom{n-k}{k}\, 2^{-(n + 2k)} ,
$$

and for $n = 4k$ this is at least $1 / ((n + 1)(n/2 + 1))$. If
$\mathcal{A}, \mathcal{B} \subseteq \mathcal{K}$ and at most an $\alpha$-fraction of
$\mathcal{K}$ is missing in $\mathcal{A}$ and at most a $\beta$-fraction in $\mathcal{B}$, then
$p(\mathcal{A}, \mathcal{B}) \ge (1 - \alpha - \beta)\, p(\mathcal{K}, \mathcal{K})$.
```

There are $\binom{n}{k} \binom{n-k}{k}$ disjoint pairs of sets with $k$ elements, each of
probability $2^{-(n + 2k)}$, and every set of $\mathcal{K}$ lies in the same number of them. For
$n = 4k$ the number of pairs is $\binom{4k}{2k} \binom{2k}{k}$, and a central binomial
coefficient $\binom{2m}{m}$ is at least $4^m / (2m + 1)$.

In Lemma 5.8 the condition is the event $A \cap B = \emptyset$ alone, without the coins.

```{prf:definition} The condition that the row and the column are disjoint
:label: def-common-information-unique-disjointness-disjoint-condition
:nonumber:

The condition with one value whose weight is $1$ at the pairs $(a, b)$ with
$a \cap b = \emptyset$ and $0$ at the other pairs.
```

```{prf:lemma} Forgetting a condition
:label: lem-common-information-unique-disjointness-forget
:nonumber:

Let $M$ be a nonnegative matrix and $\omega$ a condition with the values $z$, and let
$\bar\omega$ be the condition with one value and the weights $\sum_z \omega_z(a, b)$. Then
$C[M \mid \omega] \le C[M \mid \bar\omega]$.
```

Given the row and the column, the value of the condition is independent of the seed, so
conditioning on it does not increase the information of the seed about the row and the column.
This is the first step in the proof of Lemma 5.8 in the paper. For rows of one size and columns
of one size, the sum of the weights of the condition of unique disjointness over the coins is
$2^{n - |a| - |b|}$ at the disjoint pairs, a constant multiple of the weight of the event.

```{prf:lemma} Sets of a fixed size
:label: lem-common-information-unique-disjointness-fixed-size
:enumerator: 5.8

Let $2k \le n$ and $\varepsilon \le 1$, and let $M$ be a nonnegative matrix whose rows and
columns are the subsets of $[n]$ with $k$ elements, with $M_{ab} = 1$ if $a \cap b = \emptyset$
and $M_{ab} = 1 - \varepsilon$ if $|a \cap b| = 1$. Then

$$
C[M \mid A \cap B = \emptyset] \ge \ln 2 \cdot \frac{\varepsilon n}{8}
  + \ln \Bigl( \binom{n}{k} \binom{n-k}{k}\, 2^{-(n + 2k)} \Bigr) .
$$
```

```{prf:corollary} Sets of size $n/4$
:label: cor-common-information-unique-disjointness-quarter
:nonumber:

For $n = 4k$, in the situation of the lemma,

$$
C[M \mid A \cap B = \emptyset] \ge \ln 2 \cdot \frac{\varepsilon n}{8}
  - \ln \bigl( (n + 1)(n/2 + 1) \bigr) .
$$
```

The paper states the lemma as $C[M_k \mid A \cap B = \emptyset] \ge n/(8\rho) - O(n^{1 - \epsilon})$
bits for $k = n/4 + O(n^{1 - \epsilon})$, with $\varepsilon = 1/\rho$. The second term of the
formal statement is the logarithm of the probability that both sets have $k$ elements. For
$n = 4k$ it is of order $\ln n$. For other $k$ it is at least
$-(4k - n)^2 / n - \ln((n + 1)(2k + 1))$; this is
[the form of the lemma for $k$ near $n/4$](#lem-common-information-unique-disjointness-near-quarter)
below.

```{prf:corollary} Removal of rows and columns of a fixed size
:label: cor-common-information-unique-disjointness-removal-fixed-size
:enumerator: 5.10

Let $\rho \ge 1$, let $\mathcal{A}$ and $\mathcal{B}$ be families of subsets of $[n]$ with $k$
elements in which at most an $\alpha$-fraction and a $\beta$-fraction of all such sets are
missing, and let $M$ be a nonnegative matrix with the rows $\mathcal{A}$ and the columns
$\mathcal{B}$, with $M_{ab} = \rho$ if $a \cap b = \emptyset$ and $M_{ab} = \rho - 1$ if
$|a \cap b| = 1$. Then

$$
\operatorname{rank}_+ M \ge (1 - \alpha - \beta)\, \binom{n}{k} \binom{n-k}{k}\,
  2^{-(n + 2k)} \cdot 2^{n / (8\rho)} .
$$
```

The paper has the bound $2^{(1/(8\rho) - (\alpha + \beta) H[1/4]) n - O(n^{1 - \epsilon})}$
for $k = n/4 + O(n^{1 - \epsilon})$, where $H[1/4]$ is the binary entropy of $1/4$. Here the
removal costs the factor $1 - \alpha - \beta$ and nothing in the exponent, and for $n = 4k$ the
bound is at least $(1 - \alpha - \beta)\, 2^{n/(8\rho)} / ((n + 1)(n/2 + 1))$; for other $k$ see
[the corollary for $k$ near $n/4$](#cor-common-information-unique-disjointness-removal-near-quarter).
The corollary is
quoted as Theorem 2.13 in the paper of Braun, Fiorini and Pokutta on the average case
complexity of the stable set problem [@braun2016average], for the matrix with the entries
$\rho + 1$ and $\rho$; the entry
[Average case polyhedral complexity of the maximum stable set problem](../average-case-stable-set/index.md)
proves the results of that paper without it.

## Robustness: approximations of the correlation polytope

The paper applies these bounds to the pair of Theorem 4.5, with vertices of the correlation
polytope and inequalities of its relaxation removed.

```{prf:definition} The correlation polytope of a family
:label: def-common-information-unique-disjointness-cor-polytope-on
:nonumber:

For a family $\mathcal{B}$ of subsets of $[n]$, the polytope $P_{\mathcal{B}}$ is the convex
hull of the matrices $b b^\top$ for the indicator vectors $b$ of the sets of $\mathcal{B}$.
```

```{prf:definition} The relaxation by a family
:label: def-common-information-unique-disjointness-cor-relaxation-on
:nonumber:

For a family $\mathcal{A}$ of subsets of $[n]$, the polyhedron $Q_{\mathcal{A}}$ consists of the
matrices $x$ with $\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle \le 1$ for the
indicator vectors $a$ of the sets of $\mathcal{A}$.
```

```{prf:proposition} All subsets
:label: prop-common-information-unique-disjointness-cor-on-univ
:nonumber:

For the family of all subsets of $[n]$ these are the correlation polytope
$\operatorname{COR}(n)$ and its relaxation $Q(n)$.
```

```{prf:theorem} Approximations of the correlation polytope for families
:label: thm-common-information-unique-disjointness-xc-cor-families
:nonumber:

For $\rho \ge 1$ and families $\mathcal{A}$ and $\mathcal{B}$ of subsets of $[n]$,

$$
\operatorname{xc}\bigl(P_{\mathcal{B}}, \rho\, Q_{\mathcal{A}}\bigr)
  \ge p(\mathcal{A}, \mathcal{B}) \cdot 2^{n / (8\rho)} - 1 .
$$
```

The slack of the vertex $b b^\top$ in the inequality of $a$ of the dilate is
$(1 - |a \cap b|)^2 + \rho - 1$, as for Theorem 4.5. So the slack matrix of the pair is a matrix
on $\mathcal{A} \times \mathcal{B}$ with the shifted pattern of unique disjointness, the
extension complexity of the pair is its LP rank, and the LP rank is at least the nonnegative
rank minus one. With the estimates of the mass from the last section this gives the three
corollaries of the paper.

```{prf:corollary} Vertices and inequalities of a fixed size
:label: cor-common-information-unique-disjointness-xc-cor-fixed-size
:enumerator: 5.11

Let $\rho \ge 1$ and let $\mathcal{K}$ be the family of the subsets of $[n]$ with $k$ elements.
Then

$$
\operatorname{xc}\bigl(P_{\mathcal{K}}, \rho\, Q_{\mathcal{K}}\bigr)
  \ge \binom{n}{k} \binom{n-k}{k}\, 2^{-(n + 2k)} \cdot 2^{n / (8\rho)} - 1 .
$$
```

```{prf:corollary} Removal of vertices and inequalities
:label: cor-common-information-unique-disjointness-xc-cor-removal
:enumerator: 5.12

Let $\rho \ge 1$, and for every $k$ let at most an $\alpha$-fraction of the sets with $k$
elements be missing in $\mathcal{B}$ and at most a $\beta$-fraction in $\mathcal{A}$. Then

$$
\operatorname{xc}\bigl(P_{\mathcal{B}}, \rho\, Q_{\mathcal{A}}\bigr)
  \ge (1 - \alpha - \beta) \cdot 2^{n / (8\rho)} - 1 .
$$
```

```{prf:corollary} Removal of vertices and inequalities of a fixed size
:label: cor-common-information-unique-disjointness-xc-cor-removal-fixed-size
:enumerator: 5.13

Let $\rho \ge 1$, and let $\mathcal{A}$ and $\mathcal{B}$ be families of subsets of $[n]$ with
$k$ elements in which at most a $\beta$-fraction and an $\alpha$-fraction of all such sets are
missing. Then

$$
\operatorname{xc}\bigl(P_{\mathcal{B}}, \rho\, Q_{\mathcal{A}}\bigr)
  \ge (1 - \alpha - \beta)\, \binom{n}{k} \binom{n-k}{k}\, 2^{-(n + 2k)} \cdot 2^{n / (8\rho)} - 1 .
$$
```

In the paper the three statements read
$\log \operatorname{xc}(P_k, \rho Q_k) \ge n/(8\rho) - O(n^{1 - \epsilon})$,
$\log \operatorname{xc}(P^{\alpha}, \rho Q^{\beta}) \ge (1/(8\rho) - (\alpha + \beta))\, n - \log 3$
and
$\log \operatorname{xc}(P_k^{\alpha}, \rho Q_k^{\beta}) \ge
(1/(8\rho) - (\alpha + \beta) H[1/4])\, n - O(n^{1 - \epsilon})$,
the first and the third for $k = n/4 + O(n^{1 - \epsilon})$. As for Theorem 4.5, what the
argument gives is a bound on the extension complexity plus one.

## Robustness: sets of a fixed size near $n/4$

The paper states Lemma 5.8 and Corollaries 5.10, 5.11 and 5.13 for sets of size
$k = n/4 + O(n^{1 - \epsilon})$, with an error term $O(n^{1 - \epsilon})$ in the exponent. In
the statements above, the dependence on $k$ is the factor
$p(\mathcal{K}, \mathcal{K}) = \binom{n}{k} \binom{n-k}{k}\, 2^{-(n + 2k)}$, which was evaluated
for $n = 4k$ only. This section bounds it for every $k \le n/2$.

```{prf:lemma} A lower bound for binomial coefficients
:label: lem-common-information-unique-disjointness-binomial-lower-bound
:nonumber:

For natural numbers $m \le n$ with $n \ge 1$,

$$
\binom{n}{m} \ge \frac{2^n}{n + 1}\, \exp\Bigl( - \frac{(2m - n)^2}{n} \Bigr) .
$$
```

The number $n^n = (m + (n - m))^n$ is the sum of the $n + 1$ terms
$\binom{n}{j} m^j (n - m)^{n - j}$. The quotient of the terms of index $j + 1$ and $j$ is
$(n - j)\, m / ((j + 1)(n - m))$, which is at least $1$ for $j < m$ and at most $1$ for
$j \ge m$. So the term of index $m$ is the largest one, and
$n^n \le (n + 1) \binom{n}{m} m^m (n - m)^{n - m}$. With $x = (2m - n)/n$ one has
$m = \tfrac{n}{2} (1 + x)$ and $n - m = \tfrac{n}{2} (1 - x)$, and $1 \pm x \le e^{\pm x}$ gives
$m^m (n - m)^{n - m} \le (n/2)^n e^{m x - (n - m) x} = (n/2)^n e^{(2m - n)^2 / n}$.

```{prf:proposition} The mass of the sets of a fixed size, a lower bound
:label: prop-common-information-unique-disjointness-mass-near-quarter
:nonumber:

Let $n \ge 1$ and $2k \le n$, and let $\mathcal{K}$ be the family of the subsets of $[n]$ with
$k$ elements. Then

$$
p(\mathcal{K}, \mathcal{K}) \ge \frac{1}{(n + 1)(2k + 1)}\,
  \exp\Bigl( - \frac{(4k - n)^2}{n} \Bigr) .
$$
```

A disjoint pair of sets with $k$ elements is a set with $2k$ elements, the union, and a choice
of $k$ of its elements, so $\binom{n}{k} \binom{n-k}{k} = \binom{n}{2k} \binom{2k}{k}$ and

$$
p(\mathcal{K}, \mathcal{K}) = \binom{n}{2k}\, 2^{-n} \cdot \binom{2k}{k}\, 4^{-k} .
$$

The first factor is at least $e^{-(4k - n)^2/n} / (n + 1)$ by the lemma and the second is at
least $1/(2k + 1)$. In terms of the random sets: given the condition, the union of $A$ and $B$
is a uniform random subset of $[n]$, and $A$ is a uniform random subset of the union. For
$n = 4k$ the bound is the one of the proposition on the mass of the sets of a fixed size. For
$k = n/4 + t$ the exponent is $-16 t^2 / n$.

```{prf:lemma} Sets of a fixed size near $n/4$
:label: lem-common-information-unique-disjointness-near-quarter
:enumerator: 5.8

Let $n \ge 1$, $2k \le n$ and $\varepsilon \le 1$, and let $M$ be a nonnegative matrix whose
rows and columns are the subsets of $[n]$ with $k$ elements, with $M_{ab} = 1$ if
$a \cap b = \emptyset$ and $M_{ab} = 1 - \varepsilon$ if $|a \cap b| = 1$. Then

$$
C[M \mid A \cap B = \emptyset] \ge \ln 2 \cdot \frac{\varepsilon n}{8}
  - \frac{(4k - n)^2}{n} - \ln \bigl( (n + 1)(2k + 1) \bigr) .
$$
```

```{prf:corollary} Removal of rows and columns of a fixed size near $n/4$
:label: cor-common-information-unique-disjointness-removal-near-quarter
:enumerator: 5.10

Let $n \ge 1$, $2k \le n$ and $\rho \ge 1$, let $\mathcal{A}$ and $\mathcal{B}$ be families of
subsets of $[n]$ with $k$ elements in which at most an $\alpha$-fraction and a $\beta$-fraction
of all such sets are missing, and let $M$ be a nonnegative matrix with the rows $\mathcal{A}$
and the columns $\mathcal{B}$, with $M_{ab} = \rho$ if $a \cap b = \emptyset$ and
$M_{ab} = \rho - 1$ if $|a \cap b| = 1$. Then

$$
\operatorname{rank}_+ M \ge \frac{1 - \alpha - \beta}{(n + 1)(2k + 1)}\,
  \exp\Bigl( - \frac{(4k - n)^2}{n} \Bigr) \cdot 2^{n / (8\rho)} .
$$
```

```{prf:corollary} Vertices and inequalities of a fixed size near $n/4$
:label: cor-common-information-unique-disjointness-xc-cor-near-quarter
:enumerator: 5.11

Let $n \ge 1$, $2k \le n$ and $\rho \ge 1$, and let $\mathcal{K}$ be the family of the subsets
of $[n]$ with $k$ elements. Then

$$
\operatorname{xc}\bigl(P_{\mathcal{K}}, \rho\, Q_{\mathcal{K}}\bigr)
  \ge \frac{1}{(n + 1)(2k + 1)}\, \exp\Bigl( - \frac{(4k - n)^2}{n} \Bigr)
  \cdot 2^{n / (8\rho)} - 1 .
$$
```

```{prf:corollary} Removal of vertices and inequalities of a fixed size near $n/4$
:label: cor-common-information-unique-disjointness-xc-cor-removal-near-quarter
:enumerator: 5.13

Let $n \ge 1$, $2k \le n$ and $\rho \ge 1$, and let $\mathcal{A}$ and $\mathcal{B}$ be families
of subsets of $[n]$ with $k$ elements in which at most a $\beta$-fraction and an
$\alpha$-fraction of all such sets are missing. Then

$$
\operatorname{xc}\bigl(P_{\mathcal{B}}, \rho\, Q_{\mathcal{A}}\bigr)
  \ge \frac{1 - \alpha - \beta}{(n + 1)(2k + 1)}\, \exp\Bigl( - \frac{(4k - n)^2}{n} \Bigr)
  \cdot 2^{n / (8\rho)} - 1 .
$$
```

These are the four statements of the paper for sets of a fixed size, in their range. Let
$k = n/4 + t$ with $|t| \le c\, n^{1 - \epsilon}$. Then
$(4k - n)^2 / n \le 16 c^2 n^{1 - 2\epsilon}$, so the bounds are
$2^{n/(8\rho) - O(n^{1 - 2\epsilon} + \log n)}$, times $1 - \alpha - \beta$ where rows and
columns are removed. For $0 \lt \epsilon \lt 1$ the error term is within the
$O(n^{1 - \epsilon})$ of the paper, and smaller for $\epsilon \lt 1/2$. For $\epsilon = 1$ see
the errata.

## Robustness: submatrices of arbitrary matrices

The paper obtains its statements on unique disjointness from two theorems on the submatrices
of an arbitrary nonnegative matrix $M$ with a condition $Z$. They are formalized here as
statements of their own, the second in a corrected form; the corollaries above do not use them.
A triple $(z, a, b)$ of a value of the condition, a row and a column has the weight
$\omega_z(a, b)\, M_{ab}$, and the probabilities below are weights divided by the total weight.

```{prf:theorem} Removal of rows and columns
:label: thm-common-information-unique-disjointness-removal-general
:enumerator: 5.6

Let $M$ be a nonnegative matrix with a condition $Z$, let $R$ be a set of rows and $C$ a set
of columns, and let $S$ be the submatrix with the rows $R$ and the columns $C$. Then

$$
\begin{aligned}
P[A \in R, B \in C] \cdot C[S \mid Z] \ge{} & C[M \mid Z] - P[A \notin R]\, \ln |R^c| \\
  & - P[A \in R, B \notin C]\, \ln |C^c| - \ln 3 ,
\end{aligned}
$$

where $R^c$ and $C^c$ are the sets of the removed rows and columns.
```

The paper has the entropies $H[A \mid Z]$ and $H[B \mid Z]$ in place of the two logarithms, and
$P[B \notin C]$ in place of $P[A \in R, B \notin C]$. In that form the inequality is false.

```{prf:proposition} The printed inequality fails
:label: prop-common-information-unique-disjointness-removal-printed-fails
:nonumber:

There are a nonnegative matrix $M$ whose entries sum to one, a set $R$ of rows and a set $C$
of columns such that, without a condition and for the submatrix $S$ with the rows $R$ and the
columns $C$,

$$
P[A \in R, B \in C] \cdot C[S] \lt C[M] - P[A \notin R]\, H[A] - P[B \notin C]\, H[B] - \ln 3 .
$$
```

Take the diagonal matrix with one entry $\frac{3}{4}$ and $2048$ entries $\frac{1}{8192}$, and
let $S$ consist of the entry $\frac{3}{4}$. The common information of a diagonal matrix is the
entropy $H$ of its diagonal, because the row determines the column, and here
$H = H[A] = H[B] \ge \frac{1}{4} \ln 8192$. A matrix with one entry has common information
zero. So the left-hand side is $0$ and the right-hand side is
$H - \frac{1}{4} H - \frac{1}{4} H - \ln 3 \ge \frac{1}{8} \ln 8192 - \ln 3$, which is positive
as $3^8 = 6561 \lt 8192$.

```{prf:theorem} Families of submatrices of a matrix
:label: thm-common-information-unique-disjointness-random-general
:enumerator: 5.2

Let $M$ be a nonnegative matrix with a condition $Z$, and let $(R_i, C_i)$, $i = 1, \dots, m$,
be sets of rows and of columns such that every entry of $M$ lies in $R_i \times C_i$ for
exactly $c \ge 1$ indices $i$. Let $S_i$ be the submatrix with the rows $R_i$ and the columns
$C_i$, and let $P_i = P[A \in R_i, B \in C_i] / c$. Then

$$
\sum_{i=1}^{m} P_i \cdot C[S_i \mid Z] \ge C[M \mid Z] + \ln \frac{c}{m} .
$$
```

The numbers $P_i$ add up to one, because every entry is counted $c$ times. So the left-hand
side is the expected common information of a random member of the family, drawn with a
probability proportional to its weight under the condition. The fraction $c/m$ is the $\gamma$
of the paper.

Both proofs build a seed of $M$ from seeds of submatrices. Let $M = \sum_i M_i$ with
nonnegative matrices $M_i$, and let $\Pi$ be the seed of $M$ that is glued from seeds $\Pi_i$
of the $M_i$: its values are the pairs of an index $i$ and a value of $\Pi_i$. With the total
weights $W$ of $M$ and $W_i$ of $M_i$,

$$
W \cdot I[A, B; \Pi \mid Z] = \sum_i W_i \cdot I[A, B; \Pi_i \mid Z] + W \cdot I[A, B; i \mid Z] ,
$$

where the last term is the information of the row and the column about the index of the part.
For Theorem 5.6 the parts are the submatrix $S$, the rows outside $R$, and the entries with the
row in $R$ and the column outside $C$, all extended by zero. Their seeds are a seed of $S$, the
row $A$, and the column $B$. The index is a function of the row and the column with three
values, so the last term is at most $W \ln 3$, and the information of the seed "the row $A$" is
at most the logarithm of the number of its values, the removed rows. For Theorem 5.2 the parts
are the members of the family, extended by zero and divided by $c$. Given the row, the column
and the condition, the index is uniform on the $c$ members that contain the entry, so the last
term is at most $W (\ln m - \ln c)$.

In the formal proofs the information of a seed is multiplied by the total weight and written
as a combination of sums of $-x \ln x$ over the weights. In this form the sums over the values
of a glued seed split into the parts, and no conditional distribution has to be formed. The
formal statements are also multiplied by the total weight, so they contain no division and
include the case of total weight zero.

## Approximate fooling sets

A fooling set of a nonnegative matrix $M$ is a set of entries $(a_i, b_i)$ with positive values
such that for two different entries one of the crossed entries $M_{a_i b_j}$ and $M_{a_j b_i}$
vanishes. A rank-one term of a nonnegative factorization cannot be positive at two entries of a
fooling set, so the nonnegative rank is at least the size of the fooling set; this bound is in
the core. Cut and paste makes it quantitative: the crossed entries only need to be small. The
first step extends the entropy bound from a bit to a random variable with finitely many values.

```{prf:lemma} Entropy and square roots
:label: lem-common-information-unique-disjointness-entropy-sqrt
:enumerator: 2.5

For a distribution $p$ on a finite set,

$$
H[p] \le \ln 2 \sum_{i \ne j} \sqrt{p_i\, p_j},
$$

where the sum is over the ordered pairs of distinct points.
```

This is inequality (2) in the proof of Lemma 2.5 of the paper, $H[p] \le 2 \sum_{i \lt j}
\sqrt{p_i p_j}$ in bits. It is proved by induction on the number of points, for nonnegative
numbers $q_i$ in place of a distribution: adding a point $a$ to a set $s$ of total mass $Q$
increases the left side by the left side of Lin's inequality for $q_a$ and $Q$, which is at most
$2 \ln 2 \sqrt{q_a Q} \le 2 \ln 2 \sum_{i \in s} \sqrt{q_a q_i}$. The paper splits the points
into two groups and uses the chain rule.

```{prf:lemma} Mutual information of a uniform random variable
:label: lem-common-information-unique-disjointness-mutual-info-uniform
:enumerator: 2.5

Let $Z$ be a uniform random variable with $m$ values and $Y$ a random variable with finitely
many values, and let $Y_i$ be the distribution of $Y$ given $Z = i$. Then

$$
I[Z; Y] \ge \ln m - \frac{\ln 2}{m} \sum_{i \ne j} \bigl(1 - h^2(Y_i; Y_j)\bigr) .
$$
```

Applied to the distribution of $Z$ given $Y = k$ and averaged over $k$, the previous lemma gives
$H[Z \mid Y] \le \ln 2 \sum_{i \ne j} \sum_k \sqrt{P[Z = i, Y = k]\, P[Z = j, Y = k]}$, and for
a uniform $Z$ the inner sum is $(1 - h^2(Y_i; Y_j))/m$.

```{prf:corollary} The information-theoretic fooling set method
:label: cor-common-information-unique-disjointness-fooling-info
:enumerator: 6.1

Let $M$ be a nonnegative matrix and let $(a_1, b_1), \dots, (a_m, b_m)$ be entries with
$M_{a_i b_i} > 0$. Then

$$
\ln \operatorname{rank}_+ M \ge \ln m - \frac{\ln 2}{m} \sum_{i \ne j}
  \sqrt{\frac{M_{a_i b_j}\, M_{a_j b_i}}{M_{a_i b_i}\, M_{a_j b_j}}} .
$$
```

In bits this is $\log_2 \operatorname{rank}_+ M \ge \log_2 m - \frac{1}{m} \sum_{i \ne j}
\sqrt{\cdots}$, as in the paper. For the proof take a nonnegative factorization $M = TU$ with
$r$ terms, choose one of the $m$ entries uniformly at random, and then a term $k$ with
probability $T_{a_i k} U_{k b_i} / M_{a_i b_i}$. The mutual information of the entry and the
term is at most $\ln r$. By the previous lemma and cut and paste it is at least the right side,
since $1 - h^2(\Pi_{a_i b_i}; \Pi_{a_j b_j})$ is at most the square root in the sum. For a
fooling set all square roots vanish and the bound is $\operatorname{rank}_+ M \ge m$.

```{prf:corollary} Fooling sets and shifts
:label: cor-common-information-unique-disjointness-fooling-shift
:enumerator: 6.3

Let $(a_1, b_1), \dots, (a_m, b_m)$ with $m \ge 2$ be a fooling set of the matrix $M$, with
$M_{a_i b_i} \ge \delta_- > 0$ for all $i$ and $M_{a_i b_j} \le \delta_+$ for all $i \ne j$,
where $\delta_- \le 2 \delta_+$. Let $0 \lt \alpha \lt m$ and

$$
0 \le \rho - 1 \le \frac{\delta_-^2}{\delta_+}
  \Bigl(\frac{\log_2 (m / \alpha)}{m - 1}\Bigr)^2 .
$$

Then the matrix with the entries $M_{ab} + \rho - 1$ has nonnegative rank at least $\alpha$.
```

For the shifted matrix one of the two crossed entries is $\rho - 1$ and the other is at most
$\rho - 1 + \delta_+$, so with $x = \rho - 1$ every square root in Corollary 6.1 is at most
$\sqrt{x (x + \delta_+)} / (x + \delta_-)$. The identity

$$
\frac{(x + \delta_-)^2}{x (x + \delta_+)}
  = 1 + \frac{\delta_-^2}{x\, \delta_+} - \frac{(\delta_+ - \delta_-)^2}{\delta_+ (x + \delta_+)}
$$

and $|\delta_+ - \delta_-| \le \delta_+$ show that this is at most
$\log_2 (m/\alpha) / (m - 1)$. There are $m(m - 1)$ ordered pairs, so Corollary 6.1 gives
$\ln \operatorname{rank}_+ \ge \ln m - \ln 2 \cdot \log_2(m/\alpha) = \ln \alpha$.

```{prf:corollary} Fooling sets and shifts by rows
:label: cor-common-information-unique-disjointness-fooling-row-shift
:nonumber:

Let the fooling set, $\delta_-$, $\delta_+$ and $\alpha$ be as in Corollary 6.3, and let $y$ be
a vector indexed by the rows of $M$ with

$$
0 \le y_a \le \frac{\delta_-^2}{\delta_+}
  \Bigl(\frac{\log_2 (m / \alpha)}{m - 1}\Bigr)^2 \qquad \text{for all rows } a .
$$

Then the matrix with the entries $M_{ab} + y_a$ has nonnegative rank at least $\alpha$.
```

This is the form that approximations of a polytope need. If $S$ is the slack matrix of a
polytope $P = \{x : Ax \le b\}$ that contains the origin, the slack matrix of $P$ in its dilate
$\rho P$ is $S_{ij} + (\rho - 1)\, b_i$: the row of an inequality is shifted by $\rho - 1$ times
its right-hand side, and not at all if the inequality is tight at the origin. For the proof let
$x$ be the bound on the shifts and let $u = y_{a_i}$, $v = y_{a_j}$ for two entries of the
fooling set with $M_{a_i b_j} = 0$. The square of the term of Corollary 6.1 is at most
$u (\delta_+ + v) / ((\delta_- + u)(\delta_- + v))$, and the claim is

$$
\kappa^2 (\delta_- + u)(\delta_- + v) - u\, (\delta_+ + v) \ge 0
\qquad \text{with} \qquad \kappa = \frac{\log_2 (m / \alpha)}{m - 1}
$$

for $0 \le u, v \le x$. The left side is affine in $u$ and affine in $v$, so it suffices to
check the four corners. At $u = 0$ it is nonnegative, at $(x, x)$ this is the estimate of
Corollary 6.3, and at $(x, 0)$ it is at least $\kappa^2 \delta_-^2 - x\, \delta_+ \ge 0$.

```{prf:definition} The unit cube
:label: def-common-information-unique-disjointness-unit-cube
:nonumber:

The unit cube is $[0, 1]^n = \{x \in \mathbb{R}^n : 0 \le x_i \le 1 \text{ for all } i\}$.
```

```{prf:corollary} Approximations of the unit cube
:label: cor-common-information-unique-disjointness-unit-cube
:enumerator: 6.4

For $n \ge 1$ and $1 \le \rho \le 1 + \frac{1}{4 (2n - 1)^2}$,

$$
\operatorname{xc}\bigl([0, 1]^n, \rho\, [0, 1]^n\bigr) \ge \sqrt{2}\, n .
$$
```

The slack matrix of the unit cube has a row for each of the $2n$ inequalities $x_i \le 1$ and
$x_i \ge 0$ and a column for each vertex, with entries $0$ and $1$. In the slack matrix of the
cube in its dilate by $\rho$ the rows of the inequalities $x_i \le 1$ are shifted by $\rho - 1$
and the rows of the inequalities $x_i \ge 0$ are not. Pair the inequality $x_i \le 1$ with the
vertex whose coordinates are $1$ before position $i$ and $0$ from $i$ on, and the inequality
$x_i \ge 0$ with the vertex whose coordinates are $0$ before position $i$ and $1$ from $i$ on.
These $2n$ entries are a fooling set with $\delta_- = \delta_+ = 1$. For
$\alpha = \sqrt{2}\, n$ one has $\log_2 (2n/\alpha) = 1/2$, and the condition on the shifts
becomes $\rho - 1 \le 1 / (4 (2n - 1)^2)$. The value $\rho - 1 = (4n)^{-2}$ of the paper is in
this range. The slacks of the two inequalities of one coordinate add up to the constant $\rho$,
so by the core the extension complexity of the pair is the nonnegative rank of its slack
matrix, without a loss of one.

```{prf:definition} The cube
:label: def-common-information-unique-disjointness-cube
:nonumber:

The cube is $[-1, 1]^n = \{x \in \mathbb{R}^n : |x_i| \le 1 \text{ for all } i\}$.
```

```{prf:corollary} Approximations of the cube
:label: cor-common-information-unique-disjointness-cube
:nonumber:

For $n \ge 1$ and $1 \le \rho \le 1 + \frac{1}{2 (2n - 1)^2}$,

$$
\operatorname{xc}\bigl([-1, 1]^n, \rho\, [-1, 1]^n\bigr) \ge \sqrt{2}\, n .
$$
```

For the cube $[-1, 1]^n$ all right-hand sides are $1$, the slack matrix has the entries $0$ and
$2$, and the slack matrix of the cube in its dilate is its shift by $\rho - 1$, so that
Corollary 6.3 applies as stated. The fooling set is the one above, with the coordinates $-1$ in
place of $0$, and $\delta_- = \delta_+ = 2$. The condition of Corollary 6.3 becomes
$\rho - 1 \le 1 / (2 (2n - 1)^2)$.

:::{admonition} Stronger than the paper
:class: tip

- **Section 5, arbitrary submatrices.** A nonnegative matrix on arbitrary families
  $\mathcal{A}$ of rows and $\mathcal{B}$ of columns with the shifted pattern of unique
  disjointness has nonnegative rank at least $p(\mathcal{A}, \mathcal{B}) \cdot 2^{n/(8\rho)}$
  ([](#thm-common-information-unique-disjointness-nonneg-rank-submatrix)). The paper has no
  statement for arbitrary submatrices. The corollaries of Section 5 on the removal of rows and
  columns are derived from this one here.
- **Corollary 5.7.** The removal of an $\alpha$-fraction of the rows and a $\beta$-fraction of
  the columns of every size costs the factor $1 - \alpha - \beta$
  ([](#thm-common-information-unique-disjointness-removal-homogeneous)) and nothing in the
  exponent. The paper has the factor $2^{-(\alpha + \beta) n} / 3$; its bound follows.
- **Corollary 5.10**, which is quoted as Theorem 2.13 in [@braun2016average]. For rows and
  columns of a fixed size the removal costs the same factor $1 - \alpha - \beta$
  ([](#cor-common-information-unique-disjointness-removal-fixed-size)). The paper has the
  factor $2^{-(\alpha + \beta) H[1/4] n}$, a loss in the exponent.
- **Corollaries 5.12 and 5.13.** The bounds for the pairs of polytopes have the factor
  $1 - \alpha - \beta$ as well, in place of the two factors of the paper
  ([](#cor-common-information-unique-disjointness-xc-cor-removal),
  [](#cor-common-information-unique-disjointness-xc-cor-removal-fixed-size)). They are bounds on
  the extension complexity plus one; see the erratum on Theorem 4.5.
- **Lemma 5.8 and Corollaries 5.10, 5.11 and 5.13.** The statements for sets of a fixed size
  $k$ hold for every $k \le n/2$, with the explicit error term
  $(4k - n)^2/n + \ln((n + 1)(2k + 1))$ nats
  ([](#lem-common-information-unique-disjointness-near-quarter)). For
  $k = n/4 + O(n^{1 - \epsilon})$ this is $O(n^{1 - 2\epsilon} + \log n)$, where the paper has
  $O(n^{1 - \epsilon})$.
- **Corollary 6.3.** The bound holds when the rows are shifted by different amounts between $0$
  and $\rho - 1$ ([](#cor-common-information-unique-disjointness-fooling-row-shift)). The paper
  shifts all entries by $\rho - 1$.
- **Corollary 6.4.** For the cube $[0, 1]^n$ the bound holds for all
  $\rho - 1 \le 1/(4(2n-1)^2)$ ([](#cor-common-information-unique-disjointness-unit-cube)). The
  paper states it for $\rho - 1 = (4n)^{-2}$.
:::

:::{note}
**Differences from the paper.**
- Entropies are in nats, so the bounds of Lemma 2.4 and Theorem 4.1 carry the factor $\ln 2$.
- Seeds have finitely many values, as in the core: the common information is an infimum over the
  nonnegative factorizations with finitely many terms. The paper allows arbitrary seeds, so its
  common information is at most the one used here. Theorem 4.1 is proved here for the seeds of
  factorizations, which is what the bounds on the nonnegative rank use.
- The condition is given by its weights. The probability $2^{-n}$ of an outcome of the coins is
  left out; the common information does not change when the condition is scaled.
- The proof of Theorem 4.1 works with the sums $\tau_s \upsilon_t$ of the terms of the
  factorization and never divides by a probability. Lemma 2.4 and Lemma 3.5 are formalized as
  stated in the paper; the proof of Theorem 4.1 uses the homogeneous form of Lin's inequality
  and the identity $qr = pt$ directly.
- Theorem 4.4 is stated for $\rho > 0$. For $n \ge 1$ the entry $\rho - 1$ is nonnegative, so
  $\rho \ge 1$ as in the paper.
- Theorem 4.5 is formalized as the lower bound $2^{n/(8\rho)} - 1$, with a real exponent; see
  the erratum above.
- The two theorems on submatrices are not stated in the paper. Their proof is the argument of
  the paper for Lemma 5.8, applied to an arbitrary submatrix, with the estimate for one element
  in a form that does not depend on the submatrix. In the theorem on the nonnegative rank
  $\rho \ge 1$ is a hypothesis, because a submatrix need not contain a pair with exactly one
  common element.
- The paper derives Corollaries 5.7 and 5.10 from a general theorem on the removal of rows and
  columns (Theorem 5.6) and Corollary 5.3 from a general theorem on random submatrices
  (Theorem 5.2). Here all three follow from the bound for submatrices. Corollary 5.7 is also
  formalized with the bound as printed.
- Theorems 5.2 and 5.6 are formalized with weights instead of probabilities: both sides are
  multiplied by the total weight, so the statements contain no division and include the case
  of total weight zero. Theorem 5.6 has the logarithms of the numbers of the removed rows and
  columns where the paper has entropies; see the erratum above. In Theorem 5.2 the fraction
  $\gamma$ is $c/m$ for a family of $m$ members that covers every entry exactly $c$ times.
- Corollary 5.3 is stated in the paper for a random submatrix whose probability is proportional
  to the sum of its entries. The formal statements are for the uniform distribution: one for
  the average over a family of submatrices that covers every disjoint pair at least a
  $\gamma$-fraction of the time, and one for all submatrices with $R$ rows and $C$ columns,
  where $R$ and $C$ are arbitrary numbers and not only powers of two.
- Corollaries 5.11 to 5.13 are formalized for arbitrary families of vertices and of
  inequalities, with the constants of the statements on the nonnegative rank and with the loss
  of one of the factorization theorem for pairs, as in Theorem 4.5 (see the erratum above).
- Lemma 5.8 and Corollaries 5.10, 5.11 and 5.13 are stated in the paper with error terms
  $O(n^{1 - \epsilon})$ for $k = n/4 + O(n^{1 - \epsilon})$. The formal statements come in two
  forms, both for every $k \le n/2$: with the probability
  $\binom{n}{k}\binom{n-k}{k} 2^{-(n+2k)}$ that both sets have $k$ elements, and with the lower
  bound $e^{-(4k - n)^2/n} / ((n + 1)(2k + 1))$ for it. The lower bound for binomial
  coefficients behind it is proved here from the largest term of a binomial expansion, without
  Stirling's formula; its formal statement includes $n = 0$, where the quotient $(2m - n)^2/n$
  is read as zero.
- In Corollaries 6.1 and 6.3 the entries are a family indexed by a finite set; repetitions are
  allowed. In Corollary 6.3 the number $\delta_+$ bounds the crossed entries $M_{a_i b_j}$ with
  $i \ne j$. The paper writes it as a maximum over all pairs of entries of the fooling set, which
  would include the entries of the fooling set themselves.
- Corollary 6.4 is formalized for the cube $[0, 1]^n$ of its title, with the form of Corollary
  6.3 for shifts by rows; see the erratum above. The range $\rho - 1 \le 1/(4(2n-1)^2)$ is the
  one in the proof of the paper. The entry also has the cube $[-1, 1]^n$, to which Corollary 6.3
  applies as stated.
:::

## Coverage

This entry covers Lemmas 2.4, 2.5 and 3.5, Theorem 4.1, the first claim of Theorem 4.4, Theorem
4.5 and Corollaries 6.1, 6.3 and 6.4, the last one for the cube $[0, 1]^n$. The framework is in
the core: Facts 2.1 and 2.2 (entropy
and mutual information), Definitions 3.1 and 3.3 (common information, induced distribution),
Lemma 3.4 (the bound by the nonnegative rank) and Theorem 2.7 (the factorization theorem for
pairs). Not covered so far are the upper bounds of Proposition 4.3 with the second claim of
Theorem 4.4 (the case $\rho = 1$, where the entry on exponential lower bounds has the stronger
bound $(3/2)^n$ for the matrix $(1 - |a \cap b|)^2$), Corollary 6.6 on the bipartite matching
polytope, which the paper states without proof, and Examples 6.7 and 6.8. Of Section 5 the
entry has the bound for arbitrary submatrices, which contains inequality (15), Theorems 5.2
and 5.6, Observation 5.5, Lemma 5.8 and Corollaries 5.3, 5.7 and 5.10 to 5.13, in the forms
described above; the statements for sets of a fixed size $k$ hold for every $k \le n/2$ with
explicit error terms. Lemma 5.1 is not formalized as stated; its role is taken by the estimate for
one element with weights. Remarks 5.4 and 5.9 are not covered.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/CommonInfoUDISJ/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/common-information-unique-disjointness.md
```
