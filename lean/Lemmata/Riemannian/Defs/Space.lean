module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public section

/-!
# Geodesic spaces with tangent spaces

The setting of the entries on Riemannian optimization: a metric space `M` in which every point
`x` has a tangent space `T x`, a real inner product space, with

* the logarithm `logMap x y ∈ T x`, the initial velocity of the geodesic from `x` to `y`,
* the points `geodesic x y t`, `t ∈ [0, 1]`, of this geodesic, and
* the parallel transport `transport x y : T x → T y` along it.

A uniquely geodesic Riemannian manifold has this structure. Curvature does not enter here; it
enters through the comparison inequalities of `Defs/Comparison.lean`.
-/

namespace Lemmata.Riemannian

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)]

/-- **The laws of a geodesic space.** For a logarithm, points of geodesics and a parallel
transport:

1. the logarithm has the length of the distance, `‖logMap x y‖ = d(x, y)`;
2. the logarithm at a point is injective;
3. the point at parameter `t` of the geodesic from `x` to `y` has the logarithm `t • logMap x y`
   at `x`,
4. and the logarithm `(1 - t) • logMap y x` at `y`;
5. from a point `z` of the geodesic, `x` and `y` lie in opposite directions:
   `t • logMap z y + (1 - t) • logMap z x = 0`;
6. the transport along the geodesic from `x` to `y` maps its initial velocity to its final
   velocity, `transport x y (logMap x y) = -logMap y x`;
7. the transport from `y` to `x` is the inverse of the transport from `x` to `y`;
8. the transport from a point to itself is the identity. -/
def GeodesicLaws (logMap : ∀ x : M, M → T x) (geodesic : M → M → ℝ → M)
    (transport : ∀ x y : M, T x →ₗᵢ[ℝ] T y) : Prop :=
  (∀ x y, ‖logMap x y‖ = dist x y) ∧
  (∀ x, Function.Injective (logMap x)) ∧
  (∀ x y, ∀ t ∈ Set.Icc (0 : ℝ) 1, logMap x (geodesic x y t) = t • logMap x y) ∧
  (∀ x y, ∀ t ∈ Set.Icc (0 : ℝ) 1, logMap y (geodesic x y t) = (1 - t) • logMap y x) ∧
  (∀ x y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    t • logMap (geodesic x y t) y + (1 - t) • logMap (geodesic x y t) x = 0) ∧
  (∀ x y, transport x y (logMap x y) = -logMap y x) ∧
  (∀ x y v, transport y x (transport x y v) = v) ∧
  ∀ x v, transport x x v = v

/-- A **geodesic space**: a metric space `M` with tangent spaces `T x`, a logarithm, the points
of the geodesics and a parallel transport that satisfy `GeodesicLaws`. -/
class GeodesicSpace (M : Type u) [MetricSpace M] (T : outParam (M → Type v))
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] where
  /-- The logarithm at `x`: `logMap x y` is the initial velocity of the geodesic from `x` to `y`,
  parametrized on `[0, 1]`. -/
  logMap : ∀ x : M, M → T x
  /-- The point at parameter `t ∈ [0, 1]` of the geodesic from `x` to `y`. -/
  geodesic : M → M → ℝ → M
  /-- The parallel transport along the geodesic from `x` to `y`. -/
  transport : ∀ x y : M, T x →ₗᵢ[ℝ] T y
  /-- The laws of a geodesic space. -/
  laws : GeodesicLaws logMap geodesic transport

export GeodesicSpace (logMap geodesic transport)

end Lemmata.Riemannian
