module

public import Lemmata.Riemannian.Defs.Space
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Sets and functions on a geodesic space

* `GConvexSet X`: the set contains the geodesic between any two of its points.
* `GeodesicallyConvexOn X f` and `StronglyGeodesicallyConvexOn X f μ`: convexity of `f` along
  geodesics, the form that makes sense for every function.
* `GConvexOn X f grad`, `StronglyGConvexOn X f grad μ` and `GSmoothOn X f grad L`: the first-order
  inequalities for a function with a field `grad` of tangent vectors. For a differentiable
  function on a Riemannian manifold with its gradient these are the definitions of geodesic
  convexity, strong convexity and smoothness in the papers on Riemannian optimization; for a
  function that is not differentiable, `grad` is a choice of subgradients.
* `IsSubgradientOn X f μ x v`: the first-order inequality at one point.
* `GLipschitzGradOn X grad L`: the field `grad` is Lipschitz, with respect to the transport.
* `IsProximalPoint X f η z p`: `p` minimizes `f + d(·, z)² / (2η)` over `X`.
* `IsProjection X x p`: `p` is a point of `X` nearest to `x`.
* `geodesicAverage w x`: the weighted averages of a sequence of points along geodesics.

No differentiability is defined: a gradient is a vector field that satisfies the inequalities.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Geodesically convex set**: it contains the geodesic between any two of its points. -/
def GConvexSet (X : Set M) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, geodesic x y t ∈ X

/-- **Geodesic convexity** of a function on a set: along the geodesic between two points of the
set, `f(γ(t)) ≤ (1 - t) f(x) + t f(y)`. -/
def GeodesicallyConvexOn (X : Set M) (f : M → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (geodesic x y t) ≤ (1 - t) * f x + t * f y

/-- **Strong geodesic convexity** with modulus `μ`: along the geodesic between two points of
the set, `f(γ(t)) ≤ (1 - t) f(x) + t f(y) - (μ/2) t (1 - t) d(x, y)²`. -/
def StronglyGeodesicallyConvexOn (X : Set M) (f : M → ℝ) (μ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (geodesic x y t) ≤ (1 - t) * f x + t * f y - μ / 2 * (t * (1 - t)) * dist x y ^ 2

/-- **Subgradient**: the vector `v` at `x` is a subgradient of `f` with modulus `μ` on `X` if
`f(x) + ⟪v, logMap x y⟫ + (μ/2) d(x, y)² ≤ f(y)` for all `y ∈ X`. For `μ = 0` this is the
subgradient inequality of a geodesically convex function. -/
def IsSubgradientOn (X : Set M) (f : M → ℝ) (μ : ℝ) (x : M) (v : T x) : Prop :=
  ∀ y ∈ X, f x + ⟪v, logMap x y⟫ + μ / 2 * dist x y ^ 2 ≤ f y

/-- **Geodesic convexity with a gradient**: for all `x, y ∈ X`,
`f(x) + ⟪grad x, logMap x y⟫ ≤ f(y)`. -/
def GConvexOn (X : Set M) (f : M → ℝ) (grad : ∀ x, T x) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f x + ⟪grad x, logMap x y⟫ ≤ f y

/-- **Strong geodesic convexity with a gradient**: for all `x, y ∈ X`,
`f(x) + ⟪grad x, logMap x y⟫ + (μ/2) d(x, y)² ≤ f(y)`. -/
def StronglyGConvexOn (X : Set M) (f : M → ℝ) (grad : ∀ x, T x) (μ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f x + ⟪grad x, logMap x y⟫ + μ / 2 * dist x y ^ 2 ≤ f y

/-- **Smoothness**: for all `x, y ∈ X`,
`f(y) ≤ f(x) + ⟪grad x, logMap x y⟫ + (L/2) d(x, y)²`. -/
def GSmoothOn (X : Set M) (f : M → ℝ) (grad : ∀ x, T x) (L : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪grad x, logMap x y⟫ + L / 2 * dist x y ^ 2

/-- **Lipschitz gradient**: for all `x, y ∈ X`,
`‖grad x - transport y x (grad y)‖ ≤ L d(x, y)`. -/
def GLipschitzGradOn (X : Set M) (grad : ∀ x, T x) (L : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ‖grad x - transport y x (grad y)‖ ≤ L * dist x y

/-- **Proximal point**: `p ∈ X` minimizes `y ↦ f(y) + d(y, z)² / (2η)` over `X`. -/
def IsProximalPoint (X : Set M) (f : M → ℝ) (η : ℝ) (z p : M) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, f p + dist p z ^ 2 / (2 * η) ≤ f y + dist y z ^ 2 / (2 * η)

/-- **Projection**: `p` is a point of `X` nearest to `x`. -/
def IsProjection (X : Set M) (x p : M) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, dist p x ≤ dist y x

/-- **Geodesic averages** of a sequence `x 0, x 1, …` with weights `w`: the first is `x 0`, and
the next one lies on the geodesic from the current average to the next point, at the parameter
`w (t + 1) / (w 0 + … + w (t + 1))`. -/
noncomputable def geodesicAverage (w : ℕ → ℝ) (x : ℕ → M) : ℕ → M
  | 0 => x 0
  | t + 1 => geodesic (geodesicAverage w x t) (x (t + 1))
      (w (t + 1) / ∑ i ∈ Finset.range (t + 2), w i)

end Lemmata.Riemannian
