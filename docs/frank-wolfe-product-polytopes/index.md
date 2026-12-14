---
title: "Linear convergence of Frank–Wolfe over product polytopes [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-product-polytopes.md
```

:::{note}
This entry formalizes the paper *Linear Convergence of the Frank–Wolfe Algorithm over Product
Polytopes* by Gabriele Iommazzo, David Martínez-Rubio, Francisco Criado, Elias Wirth and Sebastian
Pokutta [@iommazzo2025linear], currently the equivalence of the pyramidal width and its affine
variant (Lemma 4.3 and Corollary 4.4), the pyramidal width of a product (Theorem 4.5), the
vertex-facet distance of a product (Proposition 4.7), the linear rate of away-step Frank–Wolfe over
a product of two polytopes (Proposition 4.8), its objective for the feasibility problem (Proposition
5.1) and the preparatory bounds of Lemma A.2; numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

- **Proof of Theorem 4.5.** The lower-bound argument uses two proper factor faces. A proper
  face of the product can also have the form $F_1\times\mathcal{P}_2$ or
  $\mathcal{P}_1\times F_2$. The formal proof handles these cases separately
  ([](#thm-frank-wolfe-product-polytopes-product-width)).
- **Polyak–Łojasiewicz inequality and Proposition 4.8.** The quadratic-growth display
  following the PL definition needs the *squared* distance to the solution set. The usual
  unconstrained implication from the gradient PL inequality to quadratic growth does not
  hold as stated for a constrained minimum. For example, on $[0,1]^2$,
  $f(x,y)=x^4+y$ satisfies PL with $\mu=1/4$ since $\|\nabla f\|^2\ge1$ and $f-f^\star\le2$.
  But along $y=0$ the gap $x^4$ cannot bound any positive multiple of the squared distance
  $x^2$ to $(0,0)$. The formal two-factor rate assumes quadratic growth on the polytope
  directly ([](#prop-frank-wolfe-product-polytopes-rate)).
:::

Away-step and pairwise Frank–Wolfe converge linearly over polytopes, at a rate governed by a
condition number of the polytope such as its pyramidal width (see [Conditional gradient methods:
away-step, fully-corrective and pairwise Frank–Wolfe](../away-step-frank-wolfe/index.md)). Many
problems are posed over products of polytopes $\mathcal{P}_1 \times \cdots \times \mathcal{P}_k$,
and the paper shows that the product is well conditioned when its factors are. For two factors the
pyramidal width of the product is $\delta_1 \delta_2/\sqrt{\delta_1^2 + \delta_2^2}$, which lies
between $\min\{\delta_1, \delta_2\}/\sqrt{2}$ and $\min\{\delta_1, \delta_2\}$ (Lemma A.2). As an
application, a point in the intersection of $k$ polytopes can be approximated by running Frank–Wolfe
over their product on an objective that penalizes the distances between the blocks.

## The pyramidal width of a product

The paper uses the pyramidal width in the form of Peña and Rodríguez: the smallest distance between
a proper face $F$ of $\mathcal{P} = \operatorname{conv}(\mathcal{V})$ and the convex hull of the
vertices outside $F$. This is the facial distance of [Conditional gradient methods: away-step,
fully-corrective and pairwise Frank–Wolfe](../away-step-frank-wolfe/index.md), where it is shown to
equal the scaling constant that drives the linear rate of away-step Frank–Wolfe (Proposition 2.31
there). The proof for products works with an affine variant.

```{prf:definition} Affine pyramidal width
:label: def-frank-wolfe-product-polytopes-affine-width
:enumerator: 4.2

The affine pyramidal width $\hat{\delta}_{\mathcal{P}}$ of
$\mathcal{P} = \operatorname{conv}(\mathcal{V})$ is the infimum of $\|a - q\|$ over proper faces $F$
of $\mathcal{P}$, points $a$ of the affine hull of $F$ and points $q$ of the convex hull of the
vertices outside $F$.
```

```{prf:corollary} The easy inequality
:label: cor-frank-wolfe-product-polytopes-affine-le
:enumerator: 4.4

The affine pyramidal width is at most the pyramidal width:
$\hat{\delta}_{\mathcal{P}} \le \delta_{\mathcal{P}}$.
```

The reverse inequality holds as well: a closest point in the affine hull of a minimizing face lies
in the face, even in its relative interior.

```{prf:lemma} Closest points lie in the relative interior
:label: lem-frank-wolfe-product-polytopes-relint
:enumerator: 4.3

Let $\mathcal{V}$ be a finite set in a finite-dimensional real inner product space. If a proper face
$F$ of $\mathcal{P} = \operatorname{conv}(\mathcal{V})$, a point $a$ of the affine hull of $F$ and a
point $q$ of the convex hull of the vertices outside $F$ satisfy
$\|a - q\| = \hat{\delta}_{\mathcal{P}}$, then $a$ lies in the relative interior of $F$: it lies in
$F$ and in no proper face of $F$.
```

```{prf:corollary} Widths equivalence
:label: cor-frank-wolfe-product-polytopes-widths
:enumerator: 4.4

In a finite-dimensional real normed space, $\hat{\delta}_{\mathcal{P}} = \delta_{\mathcal{P}}$.
```

The paper's proof picks a facet of $F$ whose affine hull separates $a$ from $F$. The formal proof
avoids facets. Suppose that $a$ lies in the affine hull of $F$ but not in $F$. The segment from $a$
to the barycenter $b$ of the vertices of $F$ enters $F$ at a point $p'$ whose minimal face $G$ is a
proper face of $F$: a point whose minimal face is all of $F$ can move in every direction of the
affine hull of $F$ without leaving $F$, which follows from Farkas' lemma. Splitting $b$ into the
barycenter of the vertices of $G$ and the barycenter $r$ of the other vertices of $F$, the segment
from $a$ to $r$ meets the affine hull of $G$ at $z = a + \tau(r - a)$ with $\tau > 0$. The point
$q + \tau(r - q)$ lies in the convex hull of the vertices outside $G$, and

$$
\|z - (q + \tau(r - q))\| = (1 - \tau)\|a - q\|.
$$

The face $G$ has fewer vertices, so induction on the number of vertices gives Corollary 4.4, and for
a minimizing face $F$ the strict decrease forces $a \in F$. If $a$ lies in a proper face $G$ of $F$,
moving $q$ toward a vertex of $F$ outside $G$ decreases the distance, because $a - q$ is orthogonal
to the affine hull of $F$; so $a$ lies in the relative interior.

```{prf:definition} The product polytope
:label: def-frank-wolfe-product-polytopes-product-vertices
:nonumber:

For finite sets $\mathcal{V}_1$ and $\mathcal{V}_2$, the product
$\operatorname{conv}(\mathcal{V}_1) \times \operatorname{conv}(\mathcal{V}_2)$ is the convex hull of
$\mathcal{V}_1 \times \mathcal{V}_2$, taken in the Euclidean product of the two spaces.
```

```{prf:theorem} The pyramidal width of a product, lower bound
:label: thm-frank-wolfe-product-polytopes-product-width
:enumerator: 4.5

Let $\mathcal{V}_1$ and $\mathcal{V}_2$ be finite nonempty sets in real inner product spaces, with
affine pyramidal widths $\hat{\delta}_1$ and $\hat{\delta}_2$. The pyramidal width of
$\operatorname{conv}(\mathcal{V}_1) \times \operatorname{conv}(\mathcal{V}_2)$, in the Euclidean
product, is at least
$\sqrt{\hat{\delta}_1^2 \hat{\delta}_2^2/(\hat{\delta}_1^2 + \hat{\delta}_2^2)}$.
```

A proper face of the product is $F_1 \times F_2$ for faces $F_i$ of the factors, exposed by the two
components of the exposing functional. If both $F_i$ are proper, there are unit vectors $u_i$ with
$\langle u_i, a - q \rangle \ge \gamma_i \ge \hat{\delta}_i$ for $a$ in the affine hull of $F_i$ and
$q$ outside, constant on $F_i$; they are obtained by projecting orthogonally to the direction of the
affine hull. The functional
$\left(\frac{\langle u_1, x \rangle}{\gamma_1} + \frac{\langle u_2, y \rangle}{\gamma_2}\right)/N$
with $N = \sqrt{1/\gamma_1^2 + 1/\gamma_2^2}$ has norm at most $1$ and separates the face from the
remaining vertices with margin $1/N$. If $F_2$ is the whole second factor (or $F_1$ the whole
first), the face is at distance at least $\hat{\delta}_1$ (or $\hat{\delta}_2$), which exceeds the
bound by Lemma A.2.

For the matching upper bound, the paper's pyramidal width (the facial distance) of each factor is
attained by a proper face $F_i$ and points $p_i \in F_i$, $q_i$ in the hull of the remaining
vertices, at distance $\delta_i$; this needs at least two vertices, as in the paper's definition.
The point $p = (p_1, p_2)$ lies in the face $F_1 \times F_2$, the point
$q = \theta (p_1, q_2) + (1 - \theta)(q_1, p_2)$ with
$\theta = \delta_1^2/(\delta_1^2 + \delta_2^2)$ lies in the hull of the remaining vertices, and

$$
\|p - q\|^2 = (1 - \theta)^2 \delta_1^2 + \theta^2 \delta_2^2 =
\frac{\delta_1^2\delta_2^2}{\delta_1^2 + \delta_2^2}.
$$

```{prf:theorem} The pyramidal width of a product, upper bound
:label: thm-frank-wolfe-product-polytopes-product-width-upper
:enumerator: 4.5

If $\mathcal{V}_1$ and $\mathcal{V}_2$ have at least two points each, with pyramidal widths
$\delta_1$ and $\delta_2$, then the pyramidal width of
$\operatorname{conv}(\mathcal{V}_1) \times \operatorname{conv}(\mathcal{V}_2)$ is at most
$\sqrt{\delta_1^2 \delta_2^2/(\delta_1^2 + \delta_2^2)}$.
```

With Corollary 4.4 the two bounds agree, which is the theorem as stated in the paper.

```{prf:theorem} The pyramidal width of a product
:label: thm-frank-wolfe-product-polytopes-product-width-eq
:enumerator: 4.5

If $\mathcal{V}_1$ and $\mathcal{V}_2$ are finite sets with at least two points each in
finite-dimensional real inner product spaces, with pyramidal widths $\delta_1$ and $\delta_2$, then
the pyramidal width of
$\operatorname{conv}(\mathcal{V}_1) \times \operatorname{conv}(\mathcal{V}_2)$ is
$\sqrt{\delta_1^2 \delta_2^2/(\delta_1^2 + \delta_2^2)}$.
```

In reciprocal form, $\delta^{-2} = \delta_1^{-2} + \delta_2^{-2}$, so the formula iterates to
products of any number of polytopes. The Euclidean product of $k + 1$ copies of a space is isometric
to the product of one copy with the product of $k$ copies, and the pyramidal width is invariant
under linear isometries.

```{prf:definition} The product of $k$ polytopes
:label: cor-frank-wolfe-product-polytopes-many-vertices
:nonumber:

For finite sets $\mathcal{V}_1, \dots, \mathcal{V}_k$ in a space $E$, the product polytope is the
convex hull of $\mathcal{V}_1 \times \dots \times \mathcal{V}_k$ in the Euclidean product of $k$
copies of $E$.
```

```{prf:corollary} Products of $k$ polytopes
:label: cor-frank-wolfe-product-polytopes-many
:enumerator: A.3

Let $\mathcal{V}_1, \dots, \mathcal{V}_k$, $k \ge 1$, be finite sets with at least two points each
in a finite-dimensional real inner product space, with pyramidal widths $\delta_i$. The pyramidal
width of their product is

$$
\delta = \Big(\sum_{i=1}^k \delta_i^{-2}\Big)^{-1/2} \ge \frac{\min_i \delta_i}{\sqrt{k}}.
$$
```

## Linear convergence

The pyramidal width bounds the progress of away-step Frank–Wolfe. The away-step entry shows that the
facial distance is a scaling constant, so the lower bound of Theorem 4.5 is one for the product, and
the linear rate under sharpness of [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and
BCG](../conditional-gradient-improvements/index.md) (Corollary 3.33 with $\theta = 1/2$) applies.
Sharpness with exponent $1/2$ is quadratic growth.

```{prf:proposition} Linear rates via the pyramidal width of the product
:label: prop-frank-wolfe-product-polytopes-rate
:enumerator: 4.8

Let $\mathcal{V}_1$ and $\mathcal{V}_2$ be finite sets in finite-dimensional real inner product
spaces with positive affine pyramidal widths,
$\alpha^2 = \hat{\delta}_1^2\hat{\delta}_2^2/(\hat{\delta}_1^2 + \hat{\delta}_2^2)$, and let $f$ be
convex and $L$-smooth with $\mu$-quadratic growth on
$\mathcal{P} = \operatorname{conv}(\mathcal{V}_1) \times \operatorname{conv}(\mathcal{V}_2)$:
$\frac{\mu}{2}\operatorname{dist}(y, \Omega^\star)^2 \le f(y) - f^\star$. Every run of away-step
Frank–Wolfe over $\mathcal{P}$ satisfies, with $D$ the diameter of
$\mathcal{V}_1 \times \mathcal{V}_2$,

$$
f(x_t) - f^\star \le \left(1 - \min\left\{\frac{1}{2}, \frac{\mu \alpha^2}{16 L
D^2}\right\}\right)^{\lfloor (t-1)/2 \rfloor}
\frac{L D^2}{2}.
$$
```

By Lemma A.2, $\alpha \ge \min\{\hat{\delta}_1, \hat{\delta}_2\}/\sqrt{2}$, and by Corollary 4.4 the
affine pyramidal widths are the pyramidal widths of the factors.

## The vertex-facet distance of a product

A second condition number of a polytope only involves its facets and its vertices. Facets are the
maximal proper faces.

```{prf:definition} Facets
:label: def-frank-wolfe-product-polytopes-facet
:nonumber:

A facet of $\mathcal{P} = \operatorname{conv}(\mathcal{V})$ is a proper face that is contained in no
other proper face.
```

```{prf:definition} Vertex-facet distance
:label: def-frank-wolfe-product-polytopes-vertex-facet
:enumerator: 4.6

The vertex-facet distance of $\mathcal{P} = \operatorname{conv}(\mathcal{V})$ is the infimum of
$\|a - v\|$ over facets $F$, points $a$ of the affine hull of $F$ and vertices $v \notin F$.
```

Unlike the pyramidal width, the vertex-facet distance does not decrease under products.

```{prf:proposition} Vertex-facet distance of the product
:label: prop-frank-wolfe-product-polytopes-vertex-facet
:enumerator: 4.7

For finite sets $\mathcal{V}_1$ and $\mathcal{V}_2$ with at least two points each, the vertex-facet
distance of $\operatorname{conv}(\mathcal{V}_1) \times \operatorname{conv}(\mathcal{V}_2)$ is the
smaller of the vertex-facet distances of the factors.
```

The faces of the product are the products $F_1 \times F_2$ of faces of the factors, including the
factors themselves. A facet is therefore $F_1 \times \mathcal{P}_2$ for a facet $F_1$ of the first
factor or $\mathcal{P}_1 \times F_2$ for a facet $F_2$ of the second: if both $F_i$ were proper, the
proper face $F_1 \times \mathcal{P}_2$ would be larger. The affine hull of
$F_1 \times \mathcal{P}_2$ projects into the affine hull of $F_1$ and contains $(a_1, b)$ for every
$a_1$ in the affine hull of $F_1$ and every vertex $b$ of the second factor, so its distances to the
remaining vertices are those of $F_1$.

## The feasibility objective

```{prf:definition} The feasibility objective
:label: def-frank-wolfe-product-polytopes-objective
:nonumber:

On the Euclidean product of $k$ copies of a real inner product space, the objective is
$f(x) = \frac{1}{2k} \sum_{i < j} \|x^i - x^j\|^2$ for $x = (x^1, \dots, x^k)$.
```

```{prf:proposition} Convexity, smoothness and PL
:label: prop-frank-wolfe-product-polytopes-objective
:enumerator: 5.1

The objective $f$ is differentiable and convex, $1$-smooth with a $1$-Lipschitz gradient, and
$\|\nabla f(x)\|^2 = 2 f(x)$. Since $f \ge 0$, it is $1$-PL:
$\frac{1}{2}\|\nabla f(x)\|^2 \ge f(x) - f^\star$.
```

With the mean $\bar{x} = \frac{1}{k}\sum_j x^j$, the identity
$\sum_{i < j} \|x^i - x^j\|^2 = k \sum_i \|x^i - \bar{x}\|^2$ writes $f(x) = \frac{1}{2}\|c(x)\|^2$
for the centering map $c(x) = (x^i - \bar{x})_i$. This map is the orthogonal projection onto the
complement of the diagonal, so $\nabla f(x) = c(x)$ and $\|c(h)\| \le \|h\|$. If the polytopes
intersect, $f^\star = 0$, and a point with $f(x) \le \varepsilon^2/(2k)$ has all its blocks within
distance $\varepsilon$ of each other.

## Preparatory bounds

```{prf:lemma} Preparatory bounds
:label: lem-frank-wolfe-product-polytopes-preparatory
:enumerator: A.2

For $a, b > 0$,
$\frac{1}{\sqrt{2}}\min\{a, b\} \le \sqrt{\frac{a^2 b^2}{a^2 + b^2}} < \min\{a, b\}$, and the middle
term is nondecreasing in $a$ and in $b$.
```

:::{admonition} Stronger than the paper
:class: tip

- **Proposition 4.8.** For two factors the rate constant $\alpha$ is given by
  $\alpha^2 = \delta_1^2 \delta_2^2/(\delta_1^2 + \delta_2^2)$, which is at least
  $\min\{\delta_1, \delta_2\}/\sqrt{2}$ ([](#prop-frank-wolfe-product-polytopes-rate)); the
  paper has $\min\{\delta_1, \delta_2\}/2$ for $k = 2$.
- **Corollary A.3.** The pyramidal width of a product of $k$ polytopes is given exactly, and
  hence $\delta \ge \min_i \delta_i/\sqrt{k}$ ([](#cor-frank-wolfe-product-polytopes-many)).
  The paper has $\min_i \delta_i/\sqrt{2}^{\lceil \log_2(k+1) \rceil}$.
- **Lemma 4.3.** The lemma does not assume that the polytope is full-dimensional
  ([](#lem-frank-wolfe-product-polytopes-relint)).
:::

:::{note}
**Differences from the paper.**
- Theorem 4.5 is also stated as two bounds: below by the affine pyramidal widths of the factors, in
  any real inner product space, and above by their pyramidal widths, for factors with at least two
  vertices as in the paper's definition. The equality uses Corollary 4.4 and is stated in finite
  dimensions, as in the paper.
- The objective of Proposition 5.1 is defined on the Euclidean product of copies of any real inner
  product space, and the proof uses the orthogonal projection onto the complement of the diagonal
  instead of the Hessian.
- Proposition 4.8 is stated for two factors, with quadratic growth on their product.
- Lemma 4.3 does not assume that the polytope is full-dimensional, and the relative interior is
  expressed by minimal faces: the point lies in the face, and its minimal face is the face itself.
  The proof avoids facets, as explained above.
- Corollary A.3 is stated with the exact value of the pyramidal width, which the exact two-factor
  formula gives by induction. Its consequence $\delta \ge \min_i \delta_i/\sqrt{k}$ improves the
  paper's bound $\min_i \delta_i/\sqrt{2}^{\lceil \log_2(k+1) \rceil}$, which the paper derives by
  splitting the product in halves and using only the lower bound
  $\min\{\delta_1, \delta_2\}/\sqrt{2}$ of Lemma A.2. The factors are copies of one space, as in the
  paper.
:::

## Coverage

This entry covers Lemma 4.3, Corollary 4.4, Theorem 4.5 with both bounds and the equality,
Proposition 4.7, Proposition 4.8 for two factors, Proposition 5.1 and Lemma A.2. It also covers
Corollary A.3, with the exact value. Not covered are the rate via the vertex-facet distance
(Proposition 4.9), which depends on an unspecified procedure of the algorithm, and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWProduct/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-product-polytopes.md
```
