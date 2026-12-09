---
title: "Riemannian optimization: the core"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-optimization-core.md
```

First-order methods on a Riemannian manifold move along geodesics instead of straight lines: a
gradient step from $x$ goes to $\exp_x(-\eta \nabla f(x))$, and distances, gradients and
convexity are those of the manifold. The analyses of such methods use little of the geometry.
They compare points through the logarithm $\log_x y$, the initial velocity of the geodesic from
$x$ to $y$, they move tangent vectors by parallel transport, and they use a small number of
inequalities for the squared distance in which the curvature appears through two constants. This
entry fixes this setting once, for the entries of the archive on Riemannian optimization. It
defines geodesic spaces with tangent spaces, the geometric constants $\zeta$ and $\delta$ and
three comparison inequalities, and it proves the geometric lemmas that the analyses share.

What is assumed and what is proved has to be said precisely. Consider a Riemannian manifold in
which every two points are joined by exactly one geodesic, this geodesic is a shortest path, and
the sectional curvature lies in $[\kappa_{\min}, \kappa_{\max}]$; Hadamard manifolds with
curvature bounded below and open hemispheres are examples. On such a manifold the three
comparison inequalities are theorems. The first follows from Toponogov's comparison theorem
[@burago2001course], which holds without completeness by the globalization theorem of
@petrunin2016globalization, together with the trigonometric lemma of Zhang and Sra
[@zhang2016first, Lemma 6]. The other two follow from the
comparison theorem for the Hessian of the distance function [@lee2018introduction, Chapter 11]
by integration along a geodesic. Mathlib has Riemannian metrics and the Levi-Civita connection,
but not yet geodesics, the exponential map, parallel transport or curvature, so these theorems
cannot yet be stated for the manifolds of Mathlib. This entry does not prove them. The
comparison inequalities are named hypotheses, and every result states which of them it uses. In
this entry they are proved for Euclidean space
([](#thm-riemannian-optimization-core-euclidean-curvature-bounds)). Numbers of results in the
cited papers refer to their arXiv versions.

## Geodesic spaces

```{prf:definition} Geodesic space
:label: def-riemannian-optimization-core-geodesic-laws
:nonumber:

Let $M$ be a metric space with a real inner product space $T_x M$ for every $x \in M$. A
*logarithm* $\log_x \colon M \to T_x M$, points $\gamma_{xy}(t) \in M$ for $x, y \in M$ and
$t \in [0, 1]$, and linear isometries $\Gamma_x^y \colon T_x M \to T_y M$ make $M$ a *geodesic
space* if for all $x, y \in M$, $t \in [0, 1]$ and $v \in T_x M$:

1. $\|\log_x y\| = d(x, y)$;
2. $\log_x$ is injective;
3. $\log_x \gamma_{xy}(t) = t \log_x y$;
4. $\log_y \gamma_{xy}(t) = (1 - t) \log_y x$;
5. $t \log_z y + (1 - t) \log_z x = 0$ for $z = \gamma_{xy}(t)$;
6. $\Gamma_x^y \log_x y = -\log_y x$;
7. $\Gamma_y^x\, \Gamma_x^y\, v = v$;
8. $\Gamma_x^x\, v = v$.
```

A Riemannian manifold in which every two points are joined by exactly one geodesic, which is a
shortest path, has this structure: $\log_x$ is the inverse of the exponential map,
$\gamma_{xy}(t) = \exp_x(t \log_x y)$ is the geodesic from $x$ to $y$, and $\Gamma_x^y$ is the
parallel transport along it. Law 4 says that the geodesic from $y$ to $x$ is the same curve, law
5 that a geodesic has no corner, and law 6 that the transport maps the initial velocity of a
geodesic to its final velocity. The manifold need not be complete: the points $\gamma_{xy}(t)$
are required for $t \in [0, 1]$ only, and no exponential map is part of the structure. A step
$x^+ = \exp_x(v)$ of an algorithm appears in the statements as the condition $\log_x x^+ = v$.

The name is shorter than the notion. In metric geometry a geodesic space is a metric space in
which every two points are joined by a shortest path. Here the space also has tangent spaces, a
logarithm and a transport, and the curve $\gamma_{xy}$ is a shortest path from $x$ to $y$ of
constant speed ([](#prop-riemannian-optimization-core-geodesic-dist)). Its points are determined
by their logarithms at $x$, by the laws 2 and 3.

In Lean the three maps and the laws form the class `GeodesicSpace M T`, where the tangent spaces
are a family of types `T x`. This is the form of the tangent spaces `TangentSpace I x` of a
manifold of Mathlib, which are inner product spaces when the manifold has a Riemannian metric.
Curvature is not part of the class.

```{prf:proposition} The ends of a geodesic
:label: prop-riemannian-optimization-core-geodesic-endpoints
:nonumber:

$\gamma_{xy}(0) = x$ and $\gamma_{xy}(1) = y$.
```

```{prf:proposition} Distances along a geodesic
:label: prop-riemannian-optimization-core-geodesic-dist
:nonumber:

For $s, t \in [0, 1]$, $d(\gamma_{xy}(s), \gamma_{xy}(t)) = |s - t|\, d(x, y)$.
```

```{prf:proposition} The reversed geodesic and the parts of a geodesic
:label: prop-riemannian-optimization-core-geodesic-parts
:nonumber:

For $s, t \in [0, 1]$, $\gamma_{yx}(1 - t) = \gamma_{xy}(t)$, and the geodesic from $x$ to the
point $z = \gamma_{xy}(t)$ is the first part of the geodesic from $x$ to $y$:
$\gamma_{xz}(s) = \gamma_{xy}(s t)$.
```

All three follow from the laws 1 to 4, since a point is determined by its logarithm at $x$ or at
$y$. For the distances, the point $\gamma_{xy}(s)$ with $s \le t$ lies on the geodesic from $x$
to $w = \gamma_{xy}(t)$ at the parameter $s/t$, and law 4 for this geodesic gives its distance
to $w$. In particular a geodesic is a Lipschitz curve, so the distance from a fixed point is
continuous along it.

```{prf:proposition} The logarithms at a point of a geodesic
:label: prop-riemannian-optimization-core-logmap-at-geodesic
:nonumber:

Let $z = \gamma_{xy}(t)$ with $t \in [0, 1]$ and let $v = \Gamma_x^z \log_x y$ be the
transported velocity. Then $\log_z x = -t\, v$ and $\log_z y = (1 - t)\, v$.
```

```{prf:proposition} The transport back is the adjoint
:label: prop-riemannian-optimization-core-transport-adjoint
:nonumber:

$\langle \Gamma_x^y u, w \rangle = \langle u, \Gamma_y^x w \rangle$ for $u \in T_x M$ and
$w \in T_y M$.
```

The first formula is law 6 for the geodesic from $x$ to $z$, and with it law 5 gives the
second. The transport back is the adjoint because it is the inverse (law 7) and an isometry:
$\langle \Gamma_x^y u, w \rangle = \langle \Gamma_y^x \Gamma_x^y u, \Gamma_y^x w \rangle$.

## The geometric constants

```{prf:definition} The constant $\zeta$
:label: def-riemannian-optimization-core-zeta
:nonumber:

For a lower bound $\kappa$ on the curvature and $r \ge 0$,

$$
\zeta_r = r \sqrt{|\kappa|}\, \coth\bigl(r \sqrt{|\kappa|}\bigr) \quad \text{if } \kappa \lt 0
\text{ and } r \gt 0, \qquad \zeta_r = 1 \quad \text{otherwise}.
$$
```

```{prf:definition} The constant $\delta$
:label: def-riemannian-optimization-core-delta
:nonumber:

For an upper bound $\kappa$ on the curvature and $r \ge 0$,

$$
\delta_r = r \sqrt{\kappa}\, \cot\bigl(r \sqrt{\kappa}\bigr) \quad \text{if } \kappa \gt 0
\text{ and } r \gt 0, \qquad \delta_r = 1 \quad \text{otherwise}.
$$
```

On a space of constant curvature $\kappa$, the Hessian of $y \mapsto \tfrac12 d(x, y)^2$ at
distance $r$ from $x$ has the eigenvalue $1$ in the direction of the geodesic through $x$ and
the eigenvalue $\zeta_r$, for $\kappa \lt 0$, or $\delta_r$, for $\kappa \gt 0$, in the
directions orthogonal to it.

```{prf:proposition} Bounds for $\zeta$
:label: prop-riemannian-optimization-core-zeta-bounds
:nonumber:

For $r \ge 0$: $\zeta_r \ge 1$ and $r \sqrt{|\kappa|} \le \zeta_r \le 1 + r \sqrt{|\kappa|}$,
where $|\kappa|$ is read as $0$ for $\kappa \ge 0$.
```

```{prf:proposition} $\zeta$ is increasing
:label: prop-riemannian-optimization-core-zeta-monotone
:nonumber:

For $0 \le r \le s$, $\zeta_r \le \zeta_s$.
```

```{prf:proposition} Bounds for $\delta$
:label: prop-riemannian-optimization-core-delta-bounds
:nonumber:

For $0 \le r \le s$, with $s \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$:
$\delta_s \le \delta_r \le 1$.
```

```{prf:proposition} The constants without curvature
:label: prop-riemannian-optimization-core-constants-flat
:nonumber:

$\zeta_r = 1$ for $\kappa \ge 0$, $\delta_r = 1$ for $\kappa \le 0$, and
$\zeta_0 = \delta_0 = 1$.
```

The function $x \coth x$ is at least $1$ because $\sinh x \le x \cosh x$, it is at least $x$
because $\cosh x \ge \sinh x$, it is at most $1 + x$ because
$x (\cosh x - \sinh x) = x e^{-x} \le \sinh x$, and its derivative
$(\sinh x \cosh x - x)/\sinh^2 x$ is nonnegative. The function $x \cot x$ is at most $1$ on
$[0, \pi)$ because $x \cos x \le \sin x$ there, and its derivative $(\sin x \cos x - x)/\sin^2 x$
is nonpositive. The constant $\delta_r$ is negative for $\pi/2 \lt r \sqrt{\kappa} \lt \pi$.

## The comparison inequalities

Curvature enters through the function $\Phi_p(y) = \tfrac12 d(y, p)^2$, whose gradient at $y$ is
$-\log_y p$. The first two inequalities bound $\Phi_p$ by its quadratic models, the third bounds
the change of its gradient.

```{prf:definition} The upper cosine inequality
:label: def-riemannian-optimization-core-cosine-upper
:nonumber:

A geodesic space satisfies the *upper cosine inequality* for the lower curvature bound $\kappa$
if for all points $x$, $y$, $p$, with $\zeta$ for $\kappa$,

$$
2 \langle \log_x y, \log_x p \rangle \le \zeta_{d(x, p)}\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 .
$$
```

```{prf:definition} The lower cosine inequality
:label: def-riemannian-optimization-core-cosine-lower
:nonumber:

A geodesic space satisfies the *lower cosine inequality* for the upper curvature bound $\kappa$
if for all points $x$, $y$, $p$ and every $D$ with $d(p, \gamma_{xy}(t)) \le D$ for all
$t \in [0, 1]$, and with $D \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$, with $\delta$ for $\kappa$,

$$
\delta_D\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle .
$$
```

```{prf:definition} The Hessian bound
:label: def-riemannian-optimization-core-hessian-bound
:nonumber:

A geodesic space satisfies the *Hessian bound* for curvature in $[\kappa_{\min}, \kappa_{\max}]$
if for all points $x$, $y$, $p$ and every $D$ as in the lower cosine inequality, with $\zeta$
for $\kappa_{\min}$ and $\delta$ for $\kappa_{\max}$,

$$
\Bigl\| \Gamma_y^x \log_y p - \log_x p + \frac{\zeta_D + \delta_D}{2} \log_x y \Bigr\|
  \le \frac{\zeta_D - \delta_D}{2}\, d(x, y) .
$$
```

```{prf:definition} Curvature bounds
:label: def-riemannian-optimization-core-curvature-bounds
:nonumber:

A geodesic space has *curvature in $[\kappa_{\min}, \kappa_{\max}]$* if it satisfies the upper
cosine inequality for $\kappa_{\min}$, the lower cosine inequality for $\kappa_{\max}$ and the
Hessian bound for $[\kappa_{\min}, \kappa_{\max}]$.
```

In Euclidean space $2 \langle y - x, p - x \rangle = \|y - x\|^2 + \|p - x\|^2 - \|y - p\|^2$ is
the law of cosines, and the two cosine inequalities say how far a curved space is from it. With
$\nabla \Phi_p(x) = -\log_x p$ they read

$$
\frac{\delta_D}{2}\, d(x, y)^2 \le
\Phi_p(y) - \Phi_p(x) - \langle \nabla \Phi_p(x), \log_x y \rangle
\le \frac{\zeta_{d(x, p)}}{2}\, d(x, y)^2 ,
$$

so $\Phi_p$ is $\delta_D$-strongly convex and $\zeta_D$-smooth along geodesics, in the sense of
the first-order inequalities. The Hessian bound is the corresponding statement for the gradient:
along the geodesic from $x$ to $y$ the transported gradient $-\Gamma_y^x \log_y p$ differs from
$-\log_x p + c \log_x y$, the gradient of a quadratic with Hessian $c = (\zeta_D + \delta_D)/2$,
by at most $\tfrac12 (\zeta_D - \delta_D)\, d(x, y)$. This is what a symmetric Hessian with
eigenvalues in $[\delta_D, \zeta_D]$ gives after integration along the geodesic.

The papers on Riemannian optimization state these facts as bounds
$\delta_D \|v\|^2 \le \operatorname{Hess} \Phi_p(y)[v, v] \le \zeta_D \|v\|^2$ on a uniquely
geodesic set of diameter $D$, and as cosine inequalities for geodesic triangles of diameter $D$.
Two points differ here. In the upper cosine inequality the constant is $\zeta$ at the distance
$d(x, p)$ alone, as in the lemma of Zhang and Sra; this form applies when $y$ is a new iterate
that is not yet known to be close to $p$. In the other two inequalities $D$ bounds the distance
from $p$ along the geodesic from $x$ to $y$, which is what the integration needs; for
$\kappa_{\max} \le 0$ this is the larger of $d(x, p)$ and $d(y, p)$
([](#prop-riemannian-optimization-core-sq-dist-geodesic)).

## Euclidean space

```{prf:definition} Euclidean space
:label: def-riemannian-optimization-core-euclidean
:nonumber:

A real inner product space $E$ is a geodesic space with $T_x E = E$, $\log_x y = y - x$,
$\gamma_{xy}(t) = x + t (y - x)$ and $\Gamma_x^y = \mathrm{id}$.
```

```{prf:theorem} Euclidean space has curvature zero
:label: thm-riemannian-optimization-core-euclidean-curvature-bounds
:nonumber:

A real inner product space has curvature in $[0, 0]$: it satisfies the two cosine inequalities
and the Hessian bound for $\kappa_{\min} = \kappa_{\max} = 0$, where $\zeta = \delta = 1$.
```

All three hold with equality: the cosine inequalities are the law of cosines, and the vector in
the Hessian bound is zero. So every result of the entries that build on this one specializes to
a statement about inner product spaces, of any dimension.

## Nonpositive curvature

For an upper curvature bound $\kappa \le 0$ the constant $\delta$ is $1$, and the lower cosine
inequality loses its condition.

```{prf:proposition} The lower cosine inequality for $\kappa \le 0$
:label: prop-riemannian-optimization-core-cosine-lower-nonpos
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then for all $x$, $y$, $p$

$$
d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle .
$$
```

```{prf:proposition} The squared distance along a geodesic
:label: prop-riemannian-optimization-core-sq-dist-geodesic
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then for all $x$, $y$, $p$ and
$t \in [0, 1]$

$$
d(p, \gamma_{xy}(t))^2 \le (1 - t)\, d(p, x)^2 + t\, d(p, y)^2 - t (1 - t)\, d(x, y)^2 ,
$$

and in particular $d(p, \gamma_{xy}(t)) \le \max\{d(p, x), d(p, y)\}$: balls are geodesically
convex.
```

```{prf:proposition} The logarithm does not increase distances
:label: prop-riemannian-optimization-core-logmap-nonexpansive
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then
$\|\log_z x - \log_z y\| \le d(x, y)$ for all $x$, $y$, $z$.
```

The first inequality says that the angle at $x$ of the triangle $x$, $y$, $p$ is at most the
angle of the Euclidean triangle with the same side lengths, which is the angle condition for
nonpositive curvature in the sense of Alexandrov. For the second, let $z = \gamma_{xy}(t)$ and
add the inequality at $z$ for the points $x$, $p$, with the weight $1 - t$, to the one for $y$,
$p$, with the weight $t$; the inner products cancel by law 5. For the third, expand
$\|\log_z x - \log_z y\|^2 = d(z, x)^2 - 2 \langle \log_z x, \log_z y \rangle + d(z, y)^2$.

## Moving hyperplanes and moving quadratics

An analysis in a tangent space $T_x M$ has to be continued in the tangent space of the next
point. The following lemmas say what happens to linear and quadratic functions of $\log_x p$
when the base point moves from $x$ to $y$. They are Lemma 26, Corollary 23 and Lemma 22 of
@martinezrubio2023accelerated; the last two are also Corollary 17 and Lemma 16 of
@martinezrubio2025accelerated.

```{prf:lemma} Moving hyperplanes, lower bound
:label: lem-riemannian-optimization-core-moving-hyperplanes-lower
:nonumber:

Let the lower cosine inequality hold for $\kappa$, and let $D$ bound the distance from $p$
along the geodesic from $x$ to $y$, with $D \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$. Then

$$
\delta_D\, d(x, y)^2 \le \langle \log_x y, \log_x p \rangle + \langle \log_y x, \log_y p \rangle .
$$
```

```{prf:lemma} Moving hyperplanes, upper bound
:label: lem-riemannian-optimization-core-moving-hyperplanes-upper
:nonumber:

Let the upper cosine inequality hold for $\kappa$, and let $d(x, p) \le D$ and $d(y, p) \le D$.
Then

$$
\langle \log_x y, \log_x p \rangle + \langle \log_y x, \log_y p \rangle \le \zeta_D\, d(x, y)^2 .
$$
```

Each bound is the sum of the cosine inequality at $x$ and the one at $y$. With $g = \log_y x$
and its transport $g^x = \Gamma_y^x g = -\log_x y$, the two bounds read
$\langle g^x, \log_x p \rangle + \delta_D \|g\|^2 \le \langle g, \log_y p \rangle
\le \langle g^x, \log_x p \rangle + \zeta_D \|g\|^2$, which is the form of the paper. In
Euclidean space this is the identity
$\langle g, p - y \rangle = \langle g, p - x \rangle + \|g\|^2$ for $g = x - y$.

In the next four lemmas $y$ is the point with $\log_x y = r\, z^x$ for a vector
$z^x \in T_x M$ and a number $r$, and
$z^y = \Gamma_x^y z^x + \log_y x = (1 - r)\, \Gamma_x^y z^x$. In Euclidean space $x + z^x$ and
$y + z^y$ are the same point.

```{prf:lemma} Moving quadratics, upper bound
:label: lem-riemannian-optimization-core-moving-quadratics-upper
:nonumber:

Let the upper cosine inequality hold for $\kappa$, let $0 \le r \le 1$, and let
$\xi \ge \zeta_{d(x, p)}$ and $\xi \ge \zeta_{d(y, p)}$. Then

$$
\|z^y - \log_y p\|^2 + (\xi - 1) \|z^y\|^2 \le \|z^x - \log_x p\|^2 + (\xi - 1) \|z^x\|^2 .
$$
```

```{prf:lemma} Moving quadratics, lower bound
:label: lem-riemannian-optimization-core-moving-quadratics-lower
:nonumber:

Let the lower cosine inequality hold for $\kappa$, let $0 \le r \le 1$, and let $D$ bound the
distance from $p$ along the geodesic from $x$ to $y$, with $D \sqrt{\kappa} \lt \pi$ if
$\kappa \gt 0$. Then

$$
\|z^x - \log_x p\|^2 + (\delta_D - 1) \|z^x\|^2
  \le \|z^y - \log_y p\|^2 + (\delta_D - 1) \|z^y\|^2 .
$$
```

For $r = 1$ and $z^x = \log_x y$ these are the two cosine inequalities. For $0 \lt r \le 1$,
expand the squares with $\Gamma_x^y z^x = -\log_y x / r$ and
$\langle z^x, \log_x p \rangle = \langle \log_x y, \log_x p \rangle / r$, and apply the cosine
inequality at $x$ with the weight $1/r$ and the one at $y$ with the weight $(1 - r)/r$; the sum
of the two is the claim. The paper states both bounds for $0 \le r \lt 1$ with the constants of
a triangle of diameter $D$ and reaches $r = 1$ by a limit. Here $r = 1$ is included, and the
upper bound needs $\xi$ only above $\zeta$ at the two distances $d(x, p)$ and $d(y, p)$.

For a vector that is transported along with $z^x$, the Hessian bound is needed.

```{prf:lemma} Moving quadratics for transported vectors, upper bound
:label: lem-riemannian-optimization-core-moving-quadratics-inexact-upper
:nonumber:

Let the upper cosine inequality hold for $\kappa_{\min}$ and the Hessian bound for
$[\kappa_{\min}, \kappa_{\max}]$. Let $0 \le r \lt 1$, $a^x \in T_x M$ and
$a^y = \Gamma_x^y a^x$, let $D$ bound the distance from $p$ along the geodesic from $x$ to $y$,
with $D \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$, and let $\xi \ge \zeta_D$. Then

$$
\begin{aligned}
& \|z^y + a^y - \log_y p\|^2 + (\xi - 1) \|z^y + a^y\|^2 \\
& \qquad \le \|z^x + a^x - \log_x p\|^2 + (\xi - 1) \|z^x + a^x\|^2
  + \frac{\xi - \delta_D}{2} \cdot \frac{r}{1 - r}\, \|a^x\|^2 .
\end{aligned}
$$
```

```{prf:lemma} Moving quadratics for transported vectors, lower bound
:label: lem-riemannian-optimization-core-moving-quadratics-inexact-lower
:nonumber:

In the same situation, with the lower cosine inequality for $\kappa_{\max}$ in place of the
upper one,

$$
\begin{aligned}
& \|z^y + a^y - \log_y p\|^2 + (\delta_D - 1) \|z^y + a^y\|^2 \\
& \qquad \ge \|z^x + a^x - \log_x p\|^2 + (\delta_D - 1) \|z^x + a^x\|^2
  - \frac{\xi - \delta_D}{2} \cdot \frac{r}{1 - r}\, \|a^x\|^2 .
\end{aligned}
$$
```

Let $u = (1 - r) z^x + a^x$, so that $z^y + a^y = \Gamma_x^y u$ and
$z^x + a^x = u + r z^x$. By the Hessian bound,
$\Gamma_y^x \log_y p = \log_x p - c\, r z^x + e$ with $c = (\xi + \delta_D)/2$ and
$\|e\| \le \tfrac12 (\xi - \delta_D)\, r \|z^x\|$. After expanding the squares and using the
cosine inequality at $x$, the upper bound reduces to

$$
-2 \langle u, e \rangle \le (\xi - \delta_D)\, r\, \langle u, z^x \rangle
  + \frac{\xi - \delta_D}{2} \cdot \frac{r}{1 - r}\, \|a^x\|^2 ,
$$

and the lower bound to the same inequality for $2 \langle u, e \rangle$. Both follow from the
Cauchy–Schwarz inequality and

$$
(1 - r) \bigl( \|u\| \|z^x\| - \langle u, z^x \rangle \bigr) \le \tfrac12 \|a^x\|^2 ,
$$

which holds because $(1 - r) z^x = u - a^x$. The paper obtains the lemma by integrating a bound
for the derivative of a potential along the geodesic, with the Gauss lemma, and bounds
$-\log(1 - r)$ by $r/(1 - r)$ at the end; here the factor $r/(1 - r)$ comes out of the algebra.

```{prf:proposition} The transported logarithm is Lipschitz
:label: prop-riemannian-optimization-core-transport-logmap-lipschitz
:nonumber:

Let the Hessian bound hold for $[\kappa_{\min}, \kappa_{\max}]$ with $\kappa_{\max} \le 0$, and
let $D$ bound the distance from $p$ along the geodesic from $x$ to $y$. Then

$$
\|\Gamma_y^x \log_y p - \log_x p\| \le \zeta_D\, d(x, y) .
$$
```

```{prf:proposition} The transported logarithm is Lipschitz, with the distances at the ends
:label: prop-riemannian-optimization-core-transport-logmap-lipschitz-hadamard
:nonumber:

Let the lower cosine inequality hold for $\kappa_{\max} \le 0$ and the Hessian bound for
$[\kappa_{\min}, \kappa_{\max}]$. Then for all $x$, $y$, $p$, with
$D = \max\{d(x, p), d(y, p)\}$,

$$
\|\Gamma_y^x \log_y p - \log_x p\| \le \zeta_D\, d(x, y) .
$$
```

This is the Lipschitz continuity of the gradient of $\Phi_p$ with the constant $\zeta_D$. The
first form follows from the Hessian bound by the triangle inequality, since $\delta_D = 1$. The
second is Proposition 18 of @roux2025implicit; it follows from the first because for
$\kappa_{\max} \le 0$ the distance from $p$ along a geodesic is at most its larger value at the
ends ([](#prop-riemannian-optimization-core-sq-dist-geodesic)).

## Coverage

This entry contains the setting and the geometric lemmas. The comparison inequalities are
hypotheses. The only space for which the entry proves them is Euclidean space, where they hold
with equality; hyperbolic spaces and spheres are not treated. The exponential map on a complete
space, functions on a geodesic space (geodesic convexity, smoothness, gradients) and the lemmas
of convex analysis that the entries on single papers share are not part of the entry yet.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/Riemannian/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-optimization-core.md
```
