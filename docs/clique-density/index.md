---
title: A short proof of Reiher’s clique density theorem
---

```{include} ../_generated/provenance/clique-density.md
```

A $K_r$-free graph on $n$ vertices has at most $(r-2)/(2(r-1))\,n^2$ edges by Turán’s theorem [@turan1941extremal], attained asymptotically by balanced complete $(r-1)$-partite graphs. Above that threshold, the *clique density problem* asks for the minimum number of $r$-cliques in a graph of given order and size.

```{prf:theorem} Reiher’s clique density theorem
:label: thm-clique-density

Any nonempty finite simple graph $G$ with $v_G \ge 1$ vertices and $e_G$ edges contains at least

$$
  \binom{k}{r} a^r + \binom{k}{r-1} a^r b
$$ (eq-clique-density-bound)

cliques of size $r \ge 3$, where $k \ge 1$ is the unique integer and $a > 0$ and $0 \le b < 1$ are the unique real numbers satisfying

$$
  k + b = \frac{v_G}{a}, \qquad \binom{k}{2} + k b = \frac{e_G}{a^2}.
$$ (eq-clique-density-params)
```

This bound was conjectured by Lovász and Simonovits [@lovasz1983number]. Whenever $a$ is an integer, equality is attained by the complete multipartite graph with $k$ parts of size $a$ and one additional part of size $v_G - k a = b a$ if $b > 0$; rounding the part sizes and adjusting $O(v_G)$ edges shows that the bound is asymptotically tight in general.

Early bounds were tight only at the Turán densities where $b = 0$. @moon1962problem and @nordhaus1963triangles gave a convex lower bound for $r = 3$; Moon and Moser also proved $r = 4$ and stated a recurrence implying the general convex bound, @bollobas1976relations proved the stronger piecewise-linear lower envelope for all $r \ge 3$, and @khadzhiivanov1978nordhaus proved that recurrence. The full scalloped bound was settled for $r = 3$ by @razborov2008minimal via flag algebras, for $r = 3, 4$ by @nikiforov2011number in a weighted formulation, and for all $r \ge 3$ by @reiher2016clique.

## The setup

We prove the inequality in a vertex-weighted form.

```{prf:definition} Weighted clique counts
:label: def-clique-density-counts

Let $G$ be a finite simple graph with vertex weights $\mathbf{x} = (x_v)_{v \in V_G} \in \mathbb{R}^{V_G}$. Writing $S_j \subseteq 2^{V_G}$ for the family of vertex sets inducing a $j$-clique in $G$, set

$$
  x_Q \coloneqq \prod_{v \in Q} x_v, \qquad C_j(\mathbf{x}) \coloneqq \sum_{Q \in S_j} x_Q.
$$ (eq-clique-density-counts)

In particular, $C_0(\mathbf{x}) = 1$ and $C_1(\mathbf{x}) = \sum_{v \in V_G} x_v$.
```

Fix an integer $k \ge 1$ and put $b(\mathbf{x}) \coloneqq C_1(\mathbf{x}) - k$. Allowing $b = 1$ as well yields a compact domain $\mathcal{X} \coloneqq \{ \mathbf{x} \in \mathbb{R}_{\ge 0}^{V_G} \mid 0 \le b(\mathbf{x}) \le 1 \}$. Define

$$
  F_j(\mathbf{x}) \coloneqq C_j(\mathbf{x}) - \binom{k}{j} - \binom{k}{j-1} b(\mathbf{x}),
$$ (eq-clique-density-defect)

which compares $C_j(\mathbf{x})$ with the weighted clique count of the complete multipartite construction with part weights $1, \dots, 1, b(\mathbf{x})$.

```{prf:proposition} Vertex-weighted clique density bound
:label: prop-clique-density-weighted

Let $G$ be a finite simple graph and let $k \ge 1$ and $r \ge 3$ be integers. For every $\mathbf{x} \in \mathcal{X}$ with $F_2(\mathbf{x}) = 0$, we have $F_r(\mathbf{x}) \ge 0$; that is, if $C_1(\mathbf{x}) = k + b$ with $0 \le b \le 1$ and $C_2(\mathbf{x}) = \binom{k}{2} + kb$, then

$$
  C_r(\mathbf{x}) \ge \binom{k}{r} + \binom{k}{r-1} b.
$$ (eq-clique-density-weighted)
```

Before proving [](#prop-clique-density-weighted), we check that it implies [](#thm-clique-density).

```{prf:proof} of [](#thm-clique-density)
:nonumber:

Eliminating $a = v_G / (k + b)$ from [](#eq-clique-density-params) yields

$$
  1 - \frac{2 e_G}{v_G^2} = q_k(b) \coloneqq \frac{k + b^2}{(k + b)^2}.
$$ (eq-clique-density-ratio)

For any $0 \le s < t \le 1$ and $k \ge 1$,

$$
  q_k(s) - q_k(t) = \frac{k(t - s)\bigl((k + t)(1 - s) + (k + s)(1 - t)\bigr)}{(k + s)^2 (k + t)^2} > 0,
$$ (eq-clique-density-ratio-mono)

so $q_k$ maps $[0, 1)$ strictly decreasingly and bijectively onto $(1/(k+1), 1/k]$. These intervals partition $(0, 1]$, and $2 e_G \le v_G(v_G - 1)$ implies $1/v_G \le 1 - 2 e_G / v_G^2 \le 1$. Thus $k$, $b$, and $a = v_G / (k + b) > 0$ are uniquely determined.

Setting $x_v \coloneqq 1 / a$ for every $v \in V_G$ gives $C_1(\mathbf{x}) = v_G / a = k + b$ and $C_2(\mathbf{x}) = e_G / a^2 = \binom{k}{2} + kb$. Applying [](#prop-clique-density-weighted) and multiplying through by $a^r$ yields [](#eq-clique-density-bound).
```

## The perturbation

Both the interior step and the boundary step rely on a single Motzkin–Straus-type perturbation principle.

```{prf:lemma} Uniform-clique support
:label: lem-clique-density-support

Let $G$ be a finite simple graph, $U \subseteq \mathbb{R}^{V_G}$ an open set, $f$ a concave function of the clique counts $(C_j)_{j \ge 0}$, and $g$ an affine function of $(C_j)_{j \ge 0}$. Suppose $\hat{\mathbf{x}}$ minimizes $f(\mathbf{x})$ over

$$
  D \coloneqq \{ \mathbf{x} \in U \cap \mathbb{R}_{\ge 0}^{V_G} \mid g(\mathbf{x}) = 0 \}
$$ (eq-clique-density-domain)

and maximizes $\|\mathbf{x}\|_2$ among all such minimizers. Then the positive-weight vertices of $\hat{\mathbf{x}}$ form a uniformly weighted clique.
```

```{prf:proof} of [](#lem-clique-density-support)
:nonumber:

For any two distinct vertices $u, w \in V_G$ with $\hat{x}_u, \hat{x}_w > 0$, vary $(x_u, x_w)$ near $(\hat{x}_u, \hat{x}_w)$ while fixing all other weights at their values in $\hat{\mathbf{x}}$, and write $h \coloneqq x_u^2 + x_w^2$.

*Local-coordinate segment.* Suppose every $C_j$ is affine in some local coordinates for $(x_u, x_w)$ near $(\hat{x}_u, \hat{x}_w)$. In those coordinates $g$ is affine and vanishes at $\hat{\mathbf{x}}$, so it vanishes along some nontrivial line segment centered at $\hat{\mathbf{x}}$. Since $U$ is open and $\hat{x}_u, \hat{x}_w > 0$, a sufficiently short segment stays inside $D$. Along it, $f$ is concave in the coordinates and attains its minimum at the midpoint, so $f$ is constant on the segment. Every point of the segment is therefore a minimizer of $f$ over $D$, so $\|\mathbf{x}\|_2^2$ — and hence $h$ — attains its maximum on the segment at the midpoint.

*Clique support.* As in @motzkin1965maxima, if $u$ and $w$ were nonadjacent, no clique would contain both, so every $C_j$ would be affine in the original coordinates $(x_u, x_w)$. But $h = x_u^2 + x_w^2$ is strictly convex along every line in these coordinates, contradicting the midpoint maximum above. Thus the positive-weight vertices form a clique.

*Uniform weights.* Suppose two positive weights are unequal, say $\hat{x}_u > \hat{x}_w > 0$. Pass to the local coordinates $(s, p) \coloneqq (x_u + x_w, x_u x_w)$. Because the discriminant $s^2 - 4p = (x_u - x_w)^2$ of $t^2 - st + p$ is strictly positive at $\hat{\mathbf{x}}$, its two roots taken in decreasing order define a continuous local inverse $(s, p) \mapsto \frac{1}{2}\bigl(s + \sqrt{s^2 - 4p},\, s - \sqrt{s^2 - 4p}\bigr)$. Since the positive-weight vertices form a clique, every $C_j$ is symmetric and multiaffine in $x_u, x_w$ (an elementary symmetric polynomial in the positive weights), hence affine in $(s, p)$. Yet $h = s^2 - 2p$ is strictly convex along every line on which $s$ varies and strictly monotone along every line on which $s$ is constant, again contradicting a midpoint maximum. Hence all positive weights are equal.
```

## The boundary

At the integer endpoints $b \in \{0, 1\}$, we need the classical convex lower bound on $r$-clique counts. For real $N > 0$, integer $r \ge 3$, and $q \in \mathbb{R}$, define

$$
  P_N(q) \coloneqq \frac{N^r}{r!} \prod_{i=1}^{r-1} \max\{1 - iq, 0\}.
$$ (eq-clique-density-profile)

Each factor $\max\{1 - iq, 0\}$ is nonnegative, nonincreasing, and convex on $\mathbb{R}$, and products preserve these three properties (for $a + b = 1$ with $a, b \ge 0$, Chebyshev’s identity gives $a u_1 v_1 + b u_2 v_2 - (a u_1 + b u_2)(a v_1 + b v_2) = ab(u_1 - u_2)(v_1 - v_2) \ge 0$). Thus $P_N$ is convex on all of $\mathbb{R}$. Moreover, for every integer $m \ge 1$,

$$
  P_N(1/m) = \binom{m}{r} \left(\frac{N}{m}\right)^r,
$$ (eq-clique-density-profile-m)

since the product vanishes when $m < r$ and equals $m(m-1)\cdots(m-r+1)/m^r$ when $m \ge r$.

```{prf:lemma} Classical convex clique density bound
:label: lem-clique-density-convex

For any finite simple graph $G$, real $N > 0$, integer $r \ge 3$, and $\mathbf{x} \in \mathbb{R}_{\ge 0}^{V_G}$ with $C_1(\mathbf{x}) = N$,

$$
  \Delta(\mathbf{x}) \coloneqq C_r(\mathbf{x}) - P_N\!\left(1 - \frac{2 C_2(\mathbf{x})}{N^2}\right) \ge 0.
$$ (eq-clique-density-convex)
```

```{prf:proof} of [](#lem-clique-density-convex)
:nonumber:

Because $P_N$ is convex on $\mathbb{R}$ and $1 - 2 C_2 / N^2$ is affine in $C_2$, the objective $\Delta$ is concave in $(C_2, C_r)$ and continuous on the compact simplex $\{ \mathbf{x} \in \mathbb{R}_{\ge 0}^{V_G} \mid C_1(\mathbf{x}) = N \}$. Choose a minimizer $\hat{\mathbf{x}}$ maximizing $\|\mathbf{x}\|_2$ among all minimizers, and apply [](#lem-clique-density-support) with $U = \mathbb{R}^{V_G}$, $f = \Delta$, and $g = C_1 - N$. The positive support of $\hat{\mathbf{x}}$ is therefore a clique of some size $m \ge 1$ with every positive weight equal to $N / m$. Then $C_2(\hat{\mathbf{x}}) = \binom{m}{2}(N / m)^2$, so $1 - 2 C_2(\hat{\mathbf{x}}) / N^2 = 1 / m$, and by [](#eq-clique-density-profile-m) we obtain $C_r(\hat{\mathbf{x}}) = \binom{m}{r}(N / m)^r = P_N(1 / m)$, hence $\Delta(\hat{\mathbf{x}}) = 0$. Minimality gives $\Delta(\mathbf{x}) \ge 0$.
```

## Proof of the weighted bound

```{prf:proof} of [](#prop-clique-density-weighted)
:nonumber:

The feasible set $\{ \mathbf{x} \in \mathcal{X} \mid F_2(\mathbf{x}) = 0 \}$ is nonempty and compact, so we may choose a minimizer $\mathbf{x}^*$ of $F_r$ maximizing $\|\mathbf{x}\|_2$ among all minimizers. Write $C_j^*$, $F_j^*$, and $b^*$ for the corresponding quantities at $\mathbf{x}^*$.

*Interior.* Suppose $0 < b^* < 1$. Apply [](#lem-clique-density-support) with the open set $U \coloneqq \{ \mathbf{x} \in \mathbb{R}^{V_G} \mid 0 < b(\mathbf{x}) < 1 \}$, $f = F_r$, $g = F_2$, and $\hat{\mathbf{x}} = \mathbf{x}^*$. Both $F_r$ and $F_2$ are affine in the clique counts, and restricting to $U \cap \mathbb{R}_{\ge 0}^{V_G} \subseteq \mathcal{X}$ preserves minimality and maximal norm. Thus the positive support of $\mathbf{x}^*$ is a clique of some order $m \ge 1$ with all positive weights equal to $(k + b^*) / m$. The constraint $F_2^* = 0$ then reads

$$
  \binom{k}{2} + k b^* = C_2^* = \binom{m}{2}\left(\frac{k + b^*}{m}\right)^2,
$$ (eq-clique-density-interior-m)

so $1 / m = (k + (b^*)^2) / (k + b^*)^2 = q_k(b^*)$. Since $0 < b^* < 1$, the strict monotonicity [](#eq-clique-density-ratio-mono) gives $1 / (k + 1) < 1 / m < 1 / k$, hence $k < m < k + 1$, contradicting that $m$ is an integer.

*Boundary.* We are left with $b^* \in \{0, 1\}$, so $N \coloneqq C_1^* = k + b^* \in \{k, k + 1\}$. By Pascal’s identity, $F_2^* = 0$ simplifies to $C_2^* = \binom{N}{2}$ and $F_r^* = C_r^* - \binom{N}{r}$. Hence $1 - 2 C_2^* / N^2 = 1 / N$. Applying [](#lem-clique-density-convex) to $\mathbf{x}^*$ together with [](#eq-clique-density-profile-m) at $m = N$ gives

$$
  0 \le \Delta(\mathbf{x}^*) = C_r^* - P_N(1 / N) = C_r^* - \binom{N}{r} = F_r^*.
$$ (eq-clique-density-boundary)

By minimality of $\mathbf{x}^*$, $F_r(\mathbf{x}) \ge 0$ for every $\mathbf{x} \in \mathcal{X}$ with $F_2(\mathbf{x}) = 0$.
```

## Remarks

The proof is a variant of @motzkin1965maxima: fixing $C_1 = 1$ and maximizing $C_2$ recovers Turán’s theorem, and running the fixed-$C_1$ perturbation on linear combinations of clique counts reduces linear clique-density inequalities to complete graphs [@zhao2023graph, Lemma 5.4.3 and Theorem 5.4.4], which already implies [](#lem-clique-density-convex). Trading the fixed-$C_1$ constraint for $F_2 = 0$ while letting $C_1 = k + b$ vary preserves a single affine constraint so [](#lem-clique-density-support) still applies, capturing the concave arches between Turán densities. Although not formalized in this entry, the same perturbation principle extends to arbitrary linear combinations of clique counts on an arch, higher-order clique densities [@ma2026clique; @li2026higher; @blekherman2026lower], and reducing $r$-clique stability [@kim2020asymptotic] to the triangle case [@pikhurko2017asymptotic].

```{literalinclude} ../../lean/Lemmata/CliqueDensity/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/clique-density.md
```
