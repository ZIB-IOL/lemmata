module

public import Lemmata.Riemannian.Defs.Euclidean

@[expose] public section

/-!
# The exponential map

In a geodesic space the logarithm at a point is injective, but not every tangent vector need be
the logarithm of a point: the space may be a ball of a manifold. A space *has an exponential
map* if every tangent vector is a logarithm; `expMap x v` is the point with logarithm `v` at
`x`. Hadamard manifolds have an exponential map, and so does Euclidean space.

Algorithms are stated without it: a step `x⁺ = expMap x v` is the condition `logMap x x⁺ = v`.
The exponential map shows that the sequences of the algorithms exist.
-/

namespace Lemmata.Riemannian

universe u v

/-- A geodesic space **has an exponential map** if every tangent vector `v` at `x` is the
logarithm of a point `expMap x v`. -/
class HasExpMap (M : Type u) [MetricSpace M] (T : outParam (M → Type v))
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] where
  /-- The exponential map at `x`. -/
  expMap : ∀ x : M, T x → M
  /-- The logarithm of `expMap x v` at `x` is `v`. -/
  logMap_expMap : ∀ (x : M) (v : T x), logMap x (expMap x v) = v

export HasExpMap (expMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The exponential map of Euclidean space**: `expMap x v = x + v`. -/
noncomputable instance euclideanExp : HasExpMap E (fun _ => E) where
  expMap x v := x + v
  logMap_expMap x v := add_sub_cancel_left x v

end Lemmata.Riemannian
