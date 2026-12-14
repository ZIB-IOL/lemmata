module

public import Lemmata.Riemannian.Defs.Comparison
public import Lemmata.Riemannian.Defs.Euclidean
public import Lemmata.Riemannian.Proof.Constants

@[expose] public section

/-!
# The comparison inequalities in Euclidean space

In a real inner product space the three comparison inequalities hold for the curvature bounds
`κmin = κmax = 0`, with equality: the two cosine inequalities are the law of cosines, and the
transported logarithm changes by exactly `-logMap x y`.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem euclidean_logMap (x y : E) : logMap x y = y - x := rfl

theorem euclidean_geodesic (x y : E) (t : ℝ) : geodesic x y t = x + t • (y - x) := rfl

theorem euclidean_transport (x y v : E) : transport x y v = v := rfl

/-- The law of cosines. -/
theorem euclidean_cosine (x y p : E) :
    2 * ⟪y - x, p - x⟫ = dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 := by
  have h1 : ‖(y - x) - (p - x)‖ ^ 2 = ‖y - x‖ ^ 2 - 2 * ⟪y - x, p - x⟫ + ‖p - x‖ ^ 2 :=
    norm_sub_sq_real _ _
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev x y, norm_sub_rev x p,
    show y - p = (y - x) - (p - x) by abel, h1]
  ring

theorem euclidean_cosineUpper : CosineUpper E 0 := fun x y p => by
  rw [zeta_of_nonneg le_rfl, one_mul, euclidean_logMap, euclidean_logMap, euclidean_cosine]

theorem euclidean_cosineLower : CosineLower E 0 := fun x y p D _ _ => by
  rw [delta_of_nonpos le_rfl, one_mul, euclidean_logMap, euclidean_logMap, euclidean_cosine]

theorem euclidean_hessianBound : HessianBound E 0 0 := fun x y p D _ _ => by
  rw [zeta_of_nonneg le_rfl, delta_of_nonpos le_rfl, euclidean_transport, euclidean_logMap,
    euclidean_logMap, euclidean_logMap]
  have h : p - y - (p - x) + ((1 + 1 : ℝ) / 2) • (y - x) = 0 := by
    rw [show ((1 + 1 : ℝ) / 2) = 1 by norm_num, one_smul]
    abel
  rw [h, norm_zero, sub_self, zero_div, zero_mul]

theorem euclidean_curvatureBounds_aux : CurvatureBounds E 0 0 :=
  ⟨euclidean_cosineUpper, euclidean_cosineLower, euclidean_hessianBound⟩

end Lemmata.Riemannian
