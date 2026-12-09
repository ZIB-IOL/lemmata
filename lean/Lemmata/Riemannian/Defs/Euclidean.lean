module

public import Lemmata.Riemannian.Defs.Space

@[expose] public section

/-!
# Euclidean space

A real inner product space is a geodesic space: every tangent space is the space itself, the
logarithm is the difference, geodesics are segments and the transport is the identity.
-/

namespace Lemmata.Riemannian

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Euclidean space.** A real inner product space `E` is a geodesic space with `T x = E`,
`logMap x y = y - x`, `geodesic x y t = x + t • (y - x)` and the identity as transport. -/
noncomputable instance euclidean : GeodesicSpace E (fun _ => E) where
  logMap x y := y - x
  geodesic x y t := x + t • (y - x)
  transport _ _ := LinearIsometry.id
  laws := by
    refine ⟨fun x y => ?_, fun x y z h => ?_, fun x y t _ => ?_, fun x y t _ => ?_,
      fun x y t _ => ?_, fun x y => ?_, fun x y v => rfl, fun x v => rfl⟩
    · rw [dist_eq_norm, norm_sub_rev]
    · simpa using h
    · simp
    · module
    · module
    · simp

end Lemmata.Riemannian
