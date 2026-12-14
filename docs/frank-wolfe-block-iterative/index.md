---
title: "Flexible block-iterative analysis for Frank–Wolfe [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-block-iterative.md
```

:::{note}
This entry formalizes results of the paper *Flexible block-iterative analysis for the Frank-Wolfe
algorithm* by Gábor Braun, Jannis Halbey, Sebastian Pokutta and Zev Woodstock [@braun2024flexible]:
the tools of the analysis (Lemmas 1.1 to 1.3, Fact 1.2), the examples showing that componentwise
step sizes need not converge (Examples 1.1 and 1.2), the progress estimate over a window of
iterations (Lemma 1.4), and the convergence of block-coordinate Frank–Wolfe for convex objectives
with short steps and with adaptive estimates of the smoothness constant (Lemma 2.1, Remark 2.1,
Theorem 2.2, Corollary 2.2) and for nonconvex objectives (Lemmas 3.1 and 3.2, Theorem 3.1); numbers
refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

- **Theorem 2.2 and Corollary 2.2.** Applying Lemma 1.3 to the sequence of window gaps
  $h_j=f(x_{jK})-f(x^\star)$ uses $h_{n_0+1}$ for the adaptive bound and $h_1$ for short steps,
  not the gaps at $x_{n_0}$ and $x_1$ as printed. The resulting denominator retains the
  term $2b/h_{n_0+1}$ or $2b/h_1$, respectively, for the applicable window weight $b$.
  The sum of the extra gaps stops at window $n-1$, not $n$
  ([](#thm-frank-wolfe-block-iterative-adaptive),
  [](#cor-frank-wolfe-block-iterative-convex-rate)).
- **Theorem 3.1.** Inverting the quadratic branch of $\rho(S,b)\le y$ requires $y\le b/2$.
  With $y=2H_0$ and $b=nKLD^2$, the threshold is $nKLD^2\ge4H_0$, not $2H_0$.
  The formal statement uses this threshold for the square-root bound and gives the
  linear-branch estimate for all $n\ge1$ ([](#thm-frank-wolfe-block-iterative-nonconvex)).
:::

Many problems minimize a smooth function over a product $C_1 \times \cdots \times C_m$ of compact
convex sets, each with its own linear minimization oracle. Block-coordinate Frank–Wolfe (BCFW)
updates in each iteration only some of the blocks, so expensive oracles can be called rarely and the
others in parallel. The paper analyzes BCFW under the mild *block-iterative* assumption that every
block is activated at least once in every $K$ consecutive iterations, which covers cyclic, parallel
and many mixed activation schemes, and proves the rates $O(K/t)$ for convex and $O(\sqrt{K/t})$ for
the Frank–Wolfe gap of nonconvex objectives.

Throughout, the blocks live in real inner product spaces $E_i$, and the product is the Hilbert sum
$\bigoplus_i E_i$ with $\|x\|^2 = \sum_i \|x^i\|^2$.

## Block-coordinate Frank–Wolfe

```{prf:definition} Block-coordinate Frank–Wolfe
:label: def-frank-wolfe-block-iterative-bcfw
:nonumber:

Let $C = C_1 \times \cdots \times C_m$ and let $g$ be a gradient field. A *run of BCFW* (Algorithm
1) with active blocks $I_t$, oracle answers $v_t$ and step sizes $\gamma_t^i \in [0, 1]$ starts at
$x_0 \in C$, and in iteration $t$ each active block $i \in I_t$ moves towards a linear minimizer
$v_t^i \in \operatorname{argmin}_{w \in C_i} \langle g(x_t)^i, w\rangle$,
$x_{t+1}^i = x_t^i + \gamma_t^i (v_t^i - x_t^i)$, while the other blocks stay.
```

```{prf:definition} Partial Frank–Wolfe gaps
:label: def-frank-wolfe-block-iterative-gaps
:nonumber:

For a gradient $g$ at $x$, the *block gap* of block $i$ is
$G_i(x) = \sup_{w \in C_i} \langle g^i, x^i - w\rangle$, and the *partial Frank–Wolfe gap* of a set
$J$ of blocks is $G_J(x) = \sum_{i \in J} G_i(x)$. The Frank–Wolfe gap is $G_I(x)$.
```

The gaps are suprema over the blocks rather than values at oracle answers, so they make sense at
every point and for every block, also those the algorithm does not touch; the analysis needs them
there.

```{prf:lemma} Partial gaps
:label: lem-frank-wolfe-block-iterative-partial-gap
:enumerator: 1.1

Let the blocks be bounded, $f$ convex on $C$, and $g$ the gradient of $f$ at $z \in C$. Then
$G_J(z) \ge 0$, and $G_J(z) \ge f(z) - f(y)$ for every $y \in C$ that agrees with $z$ outside the
blocks $J$.
```

First-order convexity gives $f(z) - f(y) \le \langle g, z - y\rangle$, and the right-hand side only
sees the blocks in $J$, where each term is at most the block gap.

## Componentwise step sizes

Frank–Wolfe converges with exact line search. The componentwise analogue does not.

```{prf:example} Componentwise step sizes need not converge
:label: ex-frank-wolfe-block-iterative-componentwise
:enumerator: 1.1

Let $C_1 = C_2 = [-1, 1]$ and $f(x) = (x^1 + x^2)^2$, with gradient $(2(x^1 + x^2), 2(x^1 + x^2))$
and $L_f = 4$. There is a run of BCFW with full activation whose steps are componentwise exact line
searches, and also componentwise short steps
$\gamma_t^i = \min\{1, G_i(x_t)/(\beta_i \|x_t^i - v_t^i\|^2)\}$ with the blockwise constants
$\beta_i = 2$ (Example 1.2), but whose iterates are $((-1)^t, (-1)^t)$. So $f(x_t) = 4$ for all $t$,
while the minimum is $0$.
```

At $x_t = (\sigma, \sigma)$ both oracles answer $-\sigma$. Moving one block alone gives
$f = (2\sigma(1 - s))^2$, minimized at $s = 1$, and the blockwise short step is $8/8 = 1$; so both
blocks jump to $-\sigma$ at once. The analysis therefore uses the short step with the global
constant $L_f$, or an adaptive estimate of it.

## The Huber perspective

The progress of one iteration is measured by the perspective of the Huber loss, which interpolates
between the two regimes of the short step.

```{prf:definition} The Huber perspective
:label: def-frank-wolfe-block-iterative-huber
:nonumber:

For $b \gt 0$, $\rho(x, b) = |x| - b/2$ if $|x| \ge b$, and $\rho(x, b) = x^2/(2b)$ otherwise.
```

```{prf:proposition} Properties of the Huber perspective
:label: prop-frank-wolfe-block-iterative-huber
:enumerator: 1.2

For $b \gt 0$, $\rho(\cdot, b)$ is nonnegative, even and increasing in $|x|$, $\rho(x, \cdot)$ is
decreasing, and $\rho(x, b) \ge x - b/2$.
```

```{prf:proposition} Subadditivity
:label: prop-frank-wolfe-block-iterative-subadditive
:enumerator: 1.2

For $b_i \gt 0$, $\sum_i \rho(x_i, b_i) \ge \rho\big(\sum_i x_i, \sum_i b_i\big)$.
```

```{prf:lemma} A quadratic bound
:label: lem-frank-wolfe-block-iterative-max-quad
:enumerator: 1.2

For $x, c \ge 0$ and $b \gt 0$, $(x - c)^2/(2b) + c \ge \rho(x, b)$.
```

The quadratic in $c$ is minimized at $c = \max(x - b, 0)$, where it equals $\rho(x, b)$. Writing
each $\rho(|x_i|, b_i)$ in this form and using $\sum_i a_i^2/b_i \ge (\sum_i a_i)^2/\sum_i b_i$
gives the subadditivity; the paper derives it from joint convexity.

```{prf:lemma} The Huber recursion
:label: lem-frank-wolfe-block-iterative-recursion
:enumerator: 1.3

Let $h_t, a_t \ge 0$ and $b \gt 0$ with $h_t - h_{t+1} \ge \rho(h_t + a_t, b)$ for all $t$. Then
$(h_t)$ decreases, $h_1 \le b/2 - a_0$, and for $t \ge 2$

$$
h_t \le \frac{2b}{t - 1 + \frac{2b}{h_1} + \sum_{k=1}^{t-1}
  \Big(\frac{2a_k}{h_1} + \big(\frac{a_k}{h_1}\big)^2\Big)} .
$$
```

The tangent line gives $h_1 \le b/2 - a_0$. Since $h_k \le h_1 \le b/2$, the step from $k = 1$ on
forces $h_k + a_k \le b$, where $\rho$ is the quadratic $(h_k + a_k)^2/(2b)$. Then
$1/h_{k+1} - 1/h_k \ge (1 + 2a_k/h_1 + (a_k/h_1)^2)/(2b)$, and the reciprocals telescope. The extra
terms $a_k$ are the partial gaps of blocks activated more than once in a window; they only help.

## Block-iterative activation and short steps

```{prf:definition} Block-iterative activation
:label: def-frank-wolfe-block-iterative-activation
:nonumber:

The active blocks satisfy *Assumption 1.1* with $K \ge 1$ if every block is active at least once in
every $K$ consecutive iterations: for all $t$ and $i$ there is $k \lt K$ with $i \in I_{t+k}$.
```

This covers singleton updates in essentially cyclic order, full parallel updates, and schemes that
call the expensive oracles only once every $K$ iterations.

```{prf:definition} Short steps
:label: def-frank-wolfe-block-iterative-short-steps
:nonumber:

A run of BCFW uses *short steps* with the smoothness estimates $M_{t+1} \gt 0$ if every active block
moves by
$\gamma_t^i = \min\{1, \langle g(x_t)^i, x_t^i - v_t^i\rangle/(M_{t+1}\|x_t^i - v_t^i\|^2)\}$.
Algorithm 3 takes $M_{t+1} = L_f$, and the adaptive Algorithm 2 estimates it.
```

```{prf:definition} Extra gaps
:label: def-frank-wolfe-block-iterative-extra-gaps
:nonumber:

For a window of $K$ iterations starting at $t$, the *extra gaps* are
$A_t = \sum_{k=1}^{K-1} G_{I_{t+k-1} \cap (I_{t+k} \cup \cdots \cup I_{t+K-1})}(x_{t+k}) \ge 0$, the
partial gaps of blocks that are active again later in the window.
```

## Progress over a window

The heart of the analysis (Lemma 1.4) bounds the progress of a window of $K$ iterations from below
by the full Frank–Wolfe gap at its start. With $g_t = g(x_t)$, the progress of one iteration is
measured by

$$
P_t = \langle g_t, x_t - x_{t+1}\rangle - \frac{M_{t+1}}{2}\|x_t - x_{t+1}\|^2
  + \frac{\|(g_t - g_{t+1})^{I \setminus I_t}\|^2}{2M_{t+1}} .
$$

On an active block with gap $G_i(x_t) = \langle g_t^i, x_t^i - v_t^i\rangle$ the short step gains
exactly $\rho(G_i(x_t), M_{t+1}\|x_t^i - v_t^i\|^2)$. The last term of $P_t$, the change of the
gradient on the inactive blocks, pays by Cauchy–Schwarz for evaluating oracle answers $w_t$ of the
inactive blocks $J$ with the new gradient. Subadditivity collects everything into

$$
P_t \ge \rho\Big(\Big|G_{I_t}(x_t) + \sum_{i \in J} \langle g_t^i - g_{t+1}^i, x_t^i -
w_t^i\rangle\Big|,
  M_{t+1} D^2\Big) ,
$$

which is part (i) in the form used below. Let $J_k = I_{t+k} \cup \cdots \cup I_{t+K-1}$ be the
blocks still active in the window from step $k$ on. Applying (i) at step $t + k$ with the inactive
blocks $J_{k+1} \setminus I_{t+k}$ pays for $G_{J_k}(x_{t+k})$ minus an error that is at most
$G_{J_{k+1} \setminus I_{t+k}}(x_{t+k+1})$, because inactive blocks do not move. Summing with
subadditivity, the gaps telescope to $G_{J_0}(x_t) + A_t$, and $J_0$ is every block under Assumption
1.1 (part (ii)):

$$
\sum_{k=0}^{K-1} P_{t+k} \ge \rho\Big(G_I(x_t) + A_t, \sum_{k=1}^{K} M_{t+k} D^2\Big) .
$$

## Convex objectives

```{prf:lemma} Progress for convex objectives
:label: lem-frank-wolfe-block-iterative-convex-progress
:enumerator: 2.1

Let the blocks be compact and convex with $\|y - z\| \le D$ on $C$, let $f$ be convex on $C$ with
gradient $g$ and minimizer $x^\star \in C$, let Assumption 1.1 hold, and let a run with short steps
for estimates $M_t \gt 0$ satisfy the condition of Fact 2.1,
$f(x_t) - f(x_{t+1}) - \langle g_{t+1}, x_t - x_{t+1}\rangle \ge \|g_t - g_{t+1}\|^2/(2M_{t+1})$, as
the adaptive Algorithm 2 ensures. Then $f(x_t)$ decreases and

$$
f(x_t) - f(x_{t+K}) \ge \rho\Big(f(x_t) - f(x^\star) + A_t, \sum_{k=1}^{K} M_{t+k} D^2\Big) .
$$
```

The condition of Fact 2.1 bounds the decrease by
$\langle g_{t+1}, x_t - x_{t+1}\rangle + \|g_t - g_{t+1}\|^2/(2M_{t+1})$, and
$\langle a, b\rangle \le \|a\|^2/(2M) + M\|b\|^2/2$ on the active blocks turns this into $P_t$. The
window bound and $G_I(x_t) \ge f(x_t) - f(x^\star)$ from Lemma 1.1 finish the proof.

```{prf:corollary} Short steps for convex objectives
:label: cor-frank-wolfe-block-iterative-convex-rate
:enumerator: 2.2

Let $f$ be convex on the whole space with an $L$-Lipschitz gradient, $x^\star \in C$ a minimizer on
$C$, and $K \ge 1$. Every run of BCFW with short steps for $M_t = L$ under Assumption 1.1 satisfies,
with $h_n = f(x_{nK}) - f(x^\star)$, $h_1 \le KLD^2/2 - A_0$ and, for $n \ge 2$,

$$
h_n \le \frac{2KLD^2}{n - 1 + \frac{2KLD^2}{h_1} + \sum_{p=1}^{n-1}
  \Big(\frac{2A_{pK}}{h_1} + \big(\frac{A_{pK}}{h_1}\big)^2\Big)} .
$$
```

For a convex function with an $L$-Lipschitz gradient, the condition of Fact 2.1 holds with
$M_t = L$; this is the co-coercivity of [the core](../frank-wolfe-core/index.md). Lemma 2.1 then
gives
$h_n - h_{n+1} \ge \rho(h_n + A_{nK}, KLD^2)$, and Lemma 1.3 solves this recursion. The rate
$O(KLD^2/n)$ after $nK$ iterations matches the rate of short-step Frank–Wolfe for $K = 1$.

### The adaptive algorithm

Algorithm 2 does not need $L$. It starts from an estimate $M_0$ and, in every iteration, multiplies
the current estimate by $\eta \le 1$, computes the short steps with it, and multiplies it by
$\tau \gt 1$ as long as the condition of Fact 2.1 fails at the candidate point. For a convex
$L$-smooth objective the condition holds for every estimate at least $L$, so the loop ends, and an
estimate is only increased from below $L$.

```{prf:definition} Adaptive estimates
:label: def-frank-wolfe-block-iterative-adaptive
:nonumber:

Estimates $M_t$ with $M_0 \gt 0$ are *adaptive estimates* for $\eta$, $\tau$ and $L$ if
$M_{t+1} = \tau^{j} \eta M_t$ for some $j \ge 0$ in every iteration, and $M_{t+1} \lt \tau L$
whenever $j \ge 1$.
```

```{prf:proposition} The estimates stay bounded
:label: prop-frank-wolfe-block-iterative-estimates
:enumerator: 2.1

For $0 \lt \eta \le 1 \lt \tau$ and $L \gt 0$, adaptive estimates are positive and
$M_t \le \max(\eta^t M_0, \tau L)$.
```

```{prf:theorem} Adaptive BCFW for convex objectives
:label: thm-frank-wolfe-block-iterative-adaptive
:enumerator: 2.2

In the setting of Lemma 2.1, let the estimates be adaptive with $0 \lt \eta \le 1 \lt \tau$, and let
$h_n = f(x_{nK}) - f(x^\star)$. Then for every $n \ge 1$

$$
h_n \le \frac{K \max(\eta^{(n-1)K+1} M_0, \tau L)\,D^2}{2} - A_{(n-1)K} .
$$

If $\eta^{n_0 K} M_0 \le \tau L$, then $h_{n_0+1} \le K\tau LD^2/2 - A_{n_0 K}$ and, for $q \ge 2$,

$$
h_{n_0+q} \le \frac{2K\tau LD^2}{q - 1 + \frac{2K\tau LD^2}{h_{n_0+1}} + \sum_{p=1}^{q-1}
  \Big(\frac{2A_{(n_0+p)K}}{h_{n_0+1}} + \big(\frac{A_{(n_0+p)K}}{h_{n_0+1}}\big)^2\Big)} .
$$
```

The window weights $\sum_{k=1}^{K} M_{t+k} D^2$ are at most $K\max(\eta^{t+1} M_0, \tau L) D^2$, so
the tangent line of $\rho$ in Lemma 2.1 gives the first bound. From the first $n_0$ with
$\eta^{n_0 K} M_0 \le \tau L$ on the weights are at most $K\tau LD^2$, and Lemma 1.3 applies to the
shifted sequence. So the adaptive algorithm converges at the rate $O(K\tau L D^2/n)$, with the same
constant as the short steps up to the factor $\tau$, and $n_0$ is about
$\log(\tau L/M_0)/(K\log\eta)$ when $M_0$ overestimates $L$.

## Nonconvex objectives

```{prf:lemma} Descent with short steps
:label: lem-frank-wolfe-block-iterative-descent
:enumerator: 3.1

Let the blocks be convex and $f$ have a gradient on $C$ that is $L$-Lipschitz there. Every run of
BCFW with short steps for $M_t = L$ satisfies
$f(x_t) - f(x_{t+1}) \ge \langle g_t, x_t - x_{t+1}\rangle/2 \ge L\|x_t - x_{t+1}\|^2/2$.
```

On each active block the step size is at most $G_i(x_t)/(L\|x_t^i - v_t^i\|^2)$, which gives
$\langle g_t, x_t - x_{t+1}\rangle \ge L\|x_t - x_{t+1}\|^2$, and the descent inequality, which
holds on $C$ for a gradient that is Lipschitz on $C$, does the rest.

```{prf:lemma} Progress over a window
:label: lem-frank-wolfe-block-iterative-batch
:enumerator: 3.2

In addition, let the blocks be compact with $\|y - z\| \le D$ on $C$ and let Assumption 1.1 hold.
Then $f(x_t) - f(x_{t+K}) \ge \rho(G_I(x_t) + A_t, KLD^2)/2$.
```

The descent inequality gives
$f(x_t) - f(x_{t+1}) \ge \langle g_t, x_t - x_{t+1}\rangle - L\|x_t - x_{t+1}\|^2/2$, and Lemma 3.1
with the Lipschitz gradient gives $f(x_t) - f(x_{t+1}) \ge \|g_t - g_{t+1}\|^2/(2L)$. So twice the
decrease pays for $P_t$, and the window bound applies.

```{prf:theorem} Nonconvex convergence
:label: thm-frank-wolfe-block-iterative-nonconvex
:enumerator: 3.1

In the setting of Lemma 3.2, with $K \ge 1$, $D \gt 0$ and $f \ge f_{\mathrm{low}}$ on $C$, let
$H_0 = f(x_0) - f_{\mathrm{low}}$. Then for every $n \ge 1$

$$
\frac{1}{n}\sum_{p=0}^{n-1} \big(G_I(x_{pK}) + A_{pK}\big) \le \frac{2H_0}{n} + \frac{KLD^2}{2} ,
$$

and if $nKLD^2 \ge 4H_0$, the average is at most $2D\sqrt{H_0KL/n}$.
```

Summing Lemma 3.2 over the windows and using subadditivity gives $\rho(S, nKLD^2) \le 2H_0$ for the
sum $S$ on the left. The tangent line gives the first bound, and for $2H_0 \le nKLD^2/2$ the
quadratic part of $\rho$ gives $S \le \sqrt{2 \cdot nKLD^2 \cdot 2H_0}$. So the smallest Frank–Wolfe
gap among the iterates $x_{pK}$ is $O(1/\sqrt{n})$.

:::{admonition} Stronger than the paper
:class: tip

**Lemma 1.1.** The partial-gap bound requires only bounded convex blocks, not compact blocks.
It is stated against every comparator in the slice, without requiring an attained minimum
or an oracle answer ([](#lem-frank-wolfe-block-iterative-partial-gap)).
:::

:::{note}
**Differences from the paper.**
- The product space is the Hilbert sum `PiLp 2`. The partial gaps are defined as suprema over
  the blocks; for compact blocks these equal the values at oracle answers used in the paper.
- The joint convexity of $\rho$ from Fact 1.2 is not stated; subadditivity is proved directly.
- In Lemma 1.3 the case $h_1 = 0$ is included, with $2b/h_1$ read as $0$.
- Lemma 1.4 is not stated on its own; its part (i) is formalized in the form with the weight
  $M_{t+1}D^2$ that the window argument uses, and part (ii) as stated. The proofs of Lemmas 2.1 and
  3.2 go through it.
- Lemma 2.1 assumes the condition of Fact 2.1 at consecutive iterates, which is what the loop of the
  adaptive Algorithm 2 guarantees, and the optimality of $x^\star$ on $C$.
- For Lemmas 3.1 and 3.2 and Theorem 3.1 the formal statements assume a Lipschitz gradient
  on $C$ and derive the descent inequality from it. Lemma 3.1 does not require compactness
  given a short-step run.
- Algorithm 2 is modeled by the properties of its estimates: each estimate is $\eta$ times the
  previous one, increased by factors $\tau$ only from below $\tau L$, which is what its loop and
  Fact 2.1 give. Theorem 2.2 takes any $n_0$ with $\eta^{n_0K}M_0 \le \tau L$ and gives a transient
  bound for every $n\ge1$. The counts of function and gradient evaluations are not formalized.
:::

## Coverage

This entry covers Lemmas 1.1 to 1.4, Fact 1.2 without joint convexity, Examples 1.1 and 1.2, Lemma
2.1, Remark 2.1, Theorem 2.2, Corollary 2.2, Lemmas 3.1 and 3.2 and Theorem 3.1. Not covered are the
counts of function, gradient and oracle evaluations (in Theorem 2.2 and Corollary 2.1), the
convergence of a subsequence to a stationary point in Theorem 3.1, and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/BlockFW/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-block-iterative.md
```
