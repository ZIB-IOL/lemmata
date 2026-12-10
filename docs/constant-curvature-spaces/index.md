---
title: "Spaces of constant curvature"
numbering:
  headings: false
---

```{include} ../_generated/provenance/constant-curvature-spaces.md
```

:::{note}
This entry does not formalize one paper. It constructs the model spaces of constant curvature as
geodesic spaces in the sense of
[Riemannian optimization: the core](../riemannian-optimization-core/index.md), so that the
results of the core and of the entries built on it apply to spaces that are not flat. This
first part constructs hyperbolic space of curvature $-1$ in the hyperboloid model
[@ratcliffe2019foundations, Chapter 3; @bridson1999metric, Chapter I.2], over an arbitrary real
inner product space, with its distance, logarithm, exponential map, geodesics and parallel
transport, and proves the hyperbolic law of cosines. The comparison inequalities of the core for
this space, the spaces of other curvatures and the sphere are the subject of later parts.
:::

The core proves its results for a *geodesic space*: a metric space $M$ with an inner product
space $T_x M$ at every point, a logarithm $\log_x \colon M \to T_x M$, points $\gamma_{xy}(t)$ of
geodesics and isometries $\Gamma_x^y \colon T_x M \to T_y M$, subject to eight laws. The only
geodesic space that the core constructs is Euclidean space. This entry constructs hyperbolic
space, the simplest space of negative curvature, and with it the laws become theorems about
explicit formulas.

Throughout, $V$ is a real inner product space. Its dimension is arbitrary and may be infinite;
for $V = \mathbb{R}^n$ the space constructed here is the hyperbolic space of dimension $n$.

## The Minkowski form and the hyperboloid

The ambient space is $\mathbb{R} \times V$. A vector $\xi = (\xi_0, \xi_s)$ has the *time
coordinate* $\xi_0$ and the *spatial part* $\xi_s$.

```{prf:definition} The Minkowski form
:label: def-constant-curvature-spaces-mink
:nonumber:

The *Minkowski form* on $\mathbb{R} \times V$ is
$\langle \xi, \eta \rangle_L = \langle \xi_s, \eta_s \rangle - \xi_0 \eta_0$.
```

The points of hyperbolic space are the vectors $\xi$ with $\langle \xi, \xi \rangle_L = -1$ and
$\xi_0 \gt 0$, the upper sheet of a hyperboloid. Such a vector is determined by its spatial
part, because $\xi_0 = \sqrt{1 + \|\xi_s\|^2}$. In Lean a point of the type `Hyperbolic V` is
therefore a structure with the single field `space`, an element of $V$; the type is not $V$
itself, which already carries the distance of Euclidean space.

```{prf:definition} The time coordinate of a point
:label: def-constant-curvature-spaces-time
:nonumber:

The *time coordinate* of the point with the spatial part $v$ is $\sqrt{1 + \|v\|^2}$.
```

```{prf:definition} The vector of a point
:label: def-constant-curvature-spaces-vec
:nonumber:

The *vector* of the point with the spatial part $v$ is
$(\sqrt{1 + \|v\|^2},\, v) \in \mathbb{R} \times V$.
```

Below, a point $x$ is identified with its vector $(x_0, x_s)$.

```{prf:proposition} The points of the hyperboloid
:label: prop-constant-curvature-spaces-points
:nonumber:

Every point $x$ satisfies $\langle x, x \rangle_L = -1$ and $x_0 \gt 0$. Every vector $\xi$ of
$\mathbb{R} \times V$ with $\langle \xi, \xi \rangle_L = -1$ and $\xi_0 \gt 0$ is the vector of
a point, and a point is determined by its vector.
```

```{prf:proposition} The reverse Cauchy–Schwarz inequality
:label: prop-constant-curvature-spaces-reverse-cauchy-schwarz
:nonumber:

For two points $x$ and $y$, $\langle x, y \rangle_L \le -1$, with equality if and only if
$x = y$.
```

The vector $\xi = y + \langle x, y \rangle_L\, x$ satisfies $\langle x, \xi \rangle_L = 0$ and
$\langle \xi, \xi \rangle_L = \langle x, y \rangle_L^2 - 1$. On such vectors the Minkowski form is
positive definite, by the proposition on the tangent frame below, so
$\langle x, y \rangle_L^2 \ge 1$, and $\langle x, y \rangle_L \le \|x_s\| \|y_s\| - x_0 y_0 \le 0$.
In the case of equality $\xi = y - x$ has $\langle \xi, \xi \rangle_L = 0$, so it vanishes.

## Tangent vectors

The tangent space of the hyperboloid at $x$ consists of the vectors $\xi$ with
$\langle x, \xi \rangle_L = 0$. With the Minkowski form it is an inner product space, but the
form is not the restriction of an inner product of the ambient space. The core needs an inner
product space at every point, and here it is $V$ itself: two linear maps identify the tangent
space at $x$ with $V$.

```{prf:definition} The map onto the tangent space
:label: def-constant-curvature-spaces-push
:nonumber:

For a point $x$ the linear map $\tau_x \colon V \to \mathbb{R} \times V$ is

$$
\tau_x(w) = \Bigl( \langle x_s, w \rangle ,\; w + \frac{\langle x_s, w \rangle}{1 + x_0}\, x_s
\Bigr) .
$$
```

```{prf:definition} The map from the ambient space
:label: def-constant-curvature-spaces-pull
:nonumber:

For a point $x$ the linear map $\pi_x \colon \mathbb{R} \times V \to V$ is
$\pi_x(\xi) = \xi_s - \tfrac{\xi_0}{1 + x_0}\, x_s$.
```

```{prf:proposition} The tangent frame
:label: prop-constant-curvature-spaces-tangent-frame
:nonumber:

Let $x$ be a point. For all $w \in V$, $\langle x, \tau_x(w) \rangle_L = 0$ and
$\pi_x(\tau_x(w)) = w$. For all $\xi$ with $\langle x, \xi \rangle_L = 0$,
$\tau_x(\pi_x(\xi)) = \xi$. For all $\xi$, $\eta$ with
$\langle x, \xi \rangle_L = \langle x, \eta \rangle_L = 0$,

$$
\langle \pi_x(\xi), \pi_x(\eta) \rangle = \langle \xi, \eta \rangle_L .
$$
```

So $\tau_x$ is an isometry of $V$ onto the tangent space at $x$ with the inverse $\pi_x$. The
map $\tau_x$ is the restriction to $\{0\} \times V$ of the Lorentz boost that takes the point
$(1, 0)$ to $x$. The proposition is a computation with $\langle x_s, \xi_s \rangle = x_0 \xi_0$,
which is the condition $\langle x, \xi \rangle_L = 0$, and $\|x_s\|^2 = x_0^2 - 1$.

## The distance

```{prf:definition} Hyperbolic space as a metric space
:label: def-constant-curvature-spaces-metric-space
:nonumber:

The *hyperbolic distance* of two points is $d(x, y) = \operatorname{arcosh}(-\langle x, y
\rangle_L)$. With it the points form a metric space.
```

```{prf:proposition} The distance
:label: prop-constant-curvature-spaces-distance
:nonumber:

For two points $x$ and $y$, $\cosh d(x, y) = -\langle x, y \rangle_L$.
```

By the reverse Cauchy–Schwarz inequality the argument of $\operatorname{arcosh}$ is at least
$1$, and the distance vanishes only for $x = y$. For the triangle inequality let $a = d(x, y)$
and $b = d(y, z)$. The vectors
$\xi = x - \cosh a \cdot y$ and $\eta = z - \cosh b \cdot y$ are tangent at $y$, with
$\langle \xi, \xi \rangle_L = \sinh^2 a$, $\langle \eta, \eta \rangle_L = \sinh^2 b$ and
$\langle \xi, \eta \rangle_L = \langle x, z \rangle_L + \cosh a \cosh b$. The Cauchy–Schwarz
inequality in the tangent space at $y$ gives

$$
\cosh d(x, z) = -\langle x, z \rangle_L \le \cosh a \cosh b + \sinh a \sinh b = \cosh(a + b) .
$$

## Logarithm and exponential map

```{prf:definition} The logarithm in the ambient space
:label: def-constant-curvature-spaces-amb-log
:nonumber:

For two points $x$ and $y$ with the distance $d = d(x, y)$,

$$
\operatorname{Log}_x y = \frac{d}{\sinh d}\, (y - \cosh d \cdot x) ,
$$

and $\operatorname{Log}_x x = 0$.
```

```{prf:definition} The logarithm
:label: def-constant-curvature-spaces-log
:nonumber:

The *logarithm* of $y$ at $x$ is $\log_x y = \pi_x(\operatorname{Log}_x y) \in V$.
```

```{prf:definition} The exponential map
:label: def-constant-curvature-spaces-exp
:nonumber:

For a point $x$ and $w \in V$, $\exp_x w$ is the point with the spatial part of

$$
\cosh \|w\| \cdot x + \frac{\sinh \|w\|}{\|w\|}\, \tau_x(w) ,
$$

and $\exp_x 0 = x$.
```

In Lean a quotient with the denominator zero is zero. So the formulas give
$\operatorname{Log}_x x = 0$ and $\exp_x 0 = x$ without a case distinction.

```{prf:proposition} The logarithm
:label: prop-constant-curvature-spaces-logarithm
:nonumber:

For two points $x$ and $y$ with $d = d(x, y)$: $\langle x, \operatorname{Log}_x y \rangle_L = 0$,
$\langle \operatorname{Log}_x y, \operatorname{Log}_x y \rangle_L = d^2$, the logarithm of the
geodesic space below is $\pi_x(\operatorname{Log}_x y)$, and

$$
y = \cosh d \cdot x + \frac{\sinh d}{d}\, \operatorname{Log}_x y .
$$
```

```{prf:proposition} The exponential map
:label: prop-constant-curvature-spaces-exponential
:nonumber:

For a point $x$ and $w \in V$, the vector of $\exp_x w$ is
$\cosh \|w\| \cdot x + \tfrac{\sinh \|w\|}{\|w\|} \tau_x(w)$, its distance from $x$ is $\|w\|$,
and $\exp_x(\log_x y) = y$ for every point $y$.
```

The vector $\zeta = \cosh \|w\| \cdot x + \tfrac{\sinh \|w\|}{\|w\|} \tau_x(w)$ has
$\langle \zeta, \zeta \rangle_L = -\cosh^2 \|w\| + \sinh^2 \|w\| = -1$, because $\tau_x(w)$ is
tangent at $x$ and has the square $\|w\|^2$. Its time coordinate is positive, because
$\langle \zeta, x \rangle_L = -\cosh \|w\| \lt 0$ and a vector on the lower sheet has a positive
Minkowski product with every point. So $\zeta$ is the vector of a point, at the distance
$\operatorname{arcosh}(\cosh \|w\|) = \|w\|$ from $x$. Its logarithm at $x$ is $w$, and
conversely the formula for $y$ in the first proposition says $\exp_x(\log_x y) = y$.

## Geodesics

The geodesic from $x$ to $y$ is $\gamma_{xy}(t) = \exp_x(t \log_x y)$.

```{prf:proposition} The points of a geodesic
:label: prop-constant-curvature-spaces-geodesic
:nonumber:

Let $x \ne y$ be points with the distance $d$, and let $t \ge 0$. Then

$$
\gamma_{xy}(t) = \frac{\sinh((1 - t)\, d)}{\sinh d}\, x + \frac{\sinh(t d)}{\sinh d}\, y .
$$
```

A *line* through $x$ is the curve $\ell(s) = \cosh s \cdot x + \sinh s \cdot u$ for a vector $u$
that is tangent at $x$ with $\langle u, u \rangle_L = 1$. By the addition theorems,
$\langle \ell(s), \ell(s') \rangle_L = -\cosh(s' - s)$, so $d(\ell(s), \ell(s')) = |s' - s|$, and

$$
\operatorname{Log}_{\ell(s)} \ell(s') = (s' - s)\, \ell'(s) , \qquad
\ell'(s) = \sinh s \cdot x + \cosh s \cdot u .
$$

The geodesic from $x$ to $y$ is $t \mapsto \ell(t d)$ for $u = \operatorname{Log}_x y / d$. This
gives the proposition, and it gives the laws of a geodesic space that are about the points of a
geodesic: the logarithms at $x$ and at $y$ of the point $\gamma_{xy}(t)$ are
$t \log_x y$ and $(1 - t) \log_y x$, and the logarithms of $x$ and $y$ at this point are
opposite, with lengths in the ratio $t : (1 - t)$.

## Parallel transport

```{prf:definition} Parallel transport in the ambient space
:label: def-constant-curvature-spaces-amb-transport
:nonumber:

For two points $x$ and $y$ the linear map $P_x^y$ of $\mathbb{R} \times V$ is

$$
P_x^y(\xi) = \xi + \frac{\langle y, \xi \rangle_L}{1 - \langle x, y \rangle_L}\, (x + y) .
$$
```

```{prf:definition} Parallel transport
:label: def-constant-curvature-spaces-transport
:nonumber:

The *parallel transport* from $x$ to $y$ is the linear isometry
$\Gamma_x^y = \pi_y \circ P_x^y \circ \tau_x$ of $V$.
```

```{prf:proposition} Parallel transport
:label: prop-constant-curvature-spaces-transport-spec
:nonumber:

Let $x$ and $y$ be points. The transport of the geodesic space below is
$\pi_y \circ P_x^y \circ \tau_x$. For all $\xi$, $\langle y, P_x^y(\xi) \rangle_L = 0$. For all
$\xi$, $\eta$ that are tangent at $x$,
$\langle P_x^y(\xi), P_x^y(\eta) \rangle_L = \langle \xi, \eta \rangle_L$. If
$\langle y, \xi \rangle_L = 0$, then $P_x^y(\xi) = \xi$. And
$P_x^y(\operatorname{Log}_x y) = -\operatorname{Log}_y x$.
```

The map $P_x^y$ takes the tangent space at $x$ isometrically onto the tangent space at $y$. It
takes the direction of the geodesic at $x$ to its direction at $y$, and it fixes the tangent
vectors at $x$ that are orthogonal to this direction, since they are orthogonal to $y$ as
well. This is the parallel transport along the geodesic from $x$ to $y$. The transport back is
the inverse: $P_y^x(P_x^y(\xi)) = \xi$ for $\xi$ tangent at $x$.

## Hyperbolic space as a geodesic space

```{prf:definition} Hyperbolic space as a geodesic space
:label: def-constant-curvature-spaces-geodesic-space
:nonumber:

Hyperbolic space over $V$, with the tangent space $V$ at every point, the logarithm $\log_x y$,
the points $\gamma_{xy}(t) = \exp_x(t \log_x y)$ and the transport $\Gamma_x^y$, is a geodesic
space in the sense of the [core](../riemannian-optimization-core/index.md).
```

```{prf:definition} The exponential map of hyperbolic space
:label: def-constant-curvature-spaces-exp-map
:nonumber:

Hyperbolic space has an exponential map in the sense of the core: $\log_x(\exp_x w) = w$ for
every point $x$ and every $w \in V$.
```

The two definitions are instances in Lean, and their proofs are the eight laws of a geodesic
space and the law of the exponential map. After them every definition and every theorem of the
core applies to hyperbolic space. The tangent space is the same inner product space $V$ at
every point; a tangent vector $w \in V$ at $x$ stands for the vector $\tau_x(w)$ of the ambient
space.

```{prf:theorem} The hyperbolic law of cosines
:label: thm-constant-curvature-spaces-law-of-cosines
:nonumber:

For three points $x$, $y$, $p$ with $a = d(x, y)$ and $b = d(x, p)$,

$$
\cosh d(y, p) = \cosh a \cosh b - \frac{\sinh a}{a}\, \frac{\sinh b}{b}\,
  \langle \log_x y, \log_x p \rangle .
$$
```

The inner product is $a b \cos \theta$ for the angle $\theta$ at $x$ between the geodesics to
$y$ and to $p$, so this is the law $\cosh c = \cosh a \cosh b - \sinh a \sinh b \cos \theta$ of
hyperbolic trigonometry. It follows by taking the Minkowski product of
$y = \cosh a \cdot x + \tfrac{\sinh a}{a} \operatorname{Log}_x y$ and
$p = \cosh b \cdot x + \tfrac{\sinh b}{b} \operatorname{Log}_x p$. For $a = 0$ the quotient
$\sinh a / a$ is zero in Lean, and so is the logarithm of $y$.

## Coverage

Covered in this part: the hyperboloid model of hyperbolic space of curvature $-1$ over an
arbitrary real inner product space, as a metric space and as a geodesic space of the core with an
exponential map, with the formulas for the distance, the logarithm, the exponential map, the
points of geodesics and the parallel transport, and the hyperbolic law of cosines.

Not covered yet: the three comparison inequalities of the core for hyperbolic space, the spaces
of other curvatures, and the sphere. Not covered: that the space constructed here is a
Riemannian manifold of constant sectional curvature $-1$ in the sense of differential geometry,
for which Mathlib has no definition yet; the other models of hyperbolic space and its isometry
group; and the relation to the upper half plane of Mathlib.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/ConstantCurvature/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/constant-curvature-spaces.md
```
