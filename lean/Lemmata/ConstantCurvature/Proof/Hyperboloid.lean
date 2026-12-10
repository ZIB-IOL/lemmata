module

public import Lemmata.ConstantCurvature.Defs.Geodesics

@[expose] public section

/-!
# Formulas for the hyperboloid model

The decomposition of a point with respect to another point, the points of a geodesic as a
combination of its end points, and the hyperbolic law of cosines.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Hyperbolic

/-- A point `y` in terms of a point `x` and the logarithm of `y` at `x`. -/
theorem vec_eq_cosh_add (x y : Hyperbolic V) :
    y.vec = Real.cosh (dist x y) • x.vec + (Real.sinh (dist x y) / dist x y) • ambLog x y := by
  have h := vec_expPt x (logVec x y)
  rwa [expPt_logVec, norm_logVec, push_logVec] at h

/-- **The points of a geodesic**, as a combination of the two end points. -/
theorem vec_geodesic (x y : Hyperbolic V) (hd : dist x y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (geodesic x y t).vec = (Real.sinh ((1 - t) * dist x y) / Real.sinh (dist x y)) • x.vec +
      (Real.sinh (t * dist x y) / Real.sinh (dist x y)) • y.vec := by
  have hs : Real.sinh (dist x y) ≠ 0 := sinh_dist_ne hd
  have hn : ‖t • logVec x y‖ = t * dist x y := by
    rw [norm_smul, norm_logVec, Real.norm_of_nonneg ht]
  rw [geodesic_eq, vec_expPt, hn, map_smul, push_logVec, smul_smul, ambLog, smul_smul]
  have h1 : Real.sinh (t * dist x y) / (t * dist x y) * t *
      (dist x y / Real.sinh (dist x y)) = Real.sinh (t * dist x y) / Real.sinh (dist x y) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · field_simp
  have h2 : Real.sinh ((1 - t) * dist x y) / Real.sinh (dist x y) =
      Real.cosh (t * dist x y) -
        Real.sinh (t * dist x y) / Real.sinh (dist x y) * Real.cosh (dist x y) := by
    have : (1 - t) * dist x y = dist x y - t * dist x y := by ring
    rw [this, Real.sinh_sub]
    field_simp
  rw [h1, h2]
  module

/-- **The hyperbolic law of cosines**, with the inner product of the two logarithms in place of
the angle. -/
theorem cosh_dist_eq (x y p : Hyperbolic V) :
    Real.cosh (dist y p) = Real.cosh (dist x y) * Real.cosh (dist x p) -
      Real.sinh (dist x y) / dist x y * (Real.sinh (dist x p) / dist x p) *
        ⟪logVec x y, logVec x p⟫ := by
  rw [cosh_dist, inner_logVec]
  nth_rewrite 1 [vec_eq_cosh_add x y, vec_eq_cosh_add x p]
  simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
    mink_vec_ambLog, mink_comm (ambLog x y) x.vec]
  ring

/-- The transport fixes the vectors that are orthogonal to the end point. -/
theorem ambTransport_of_mink_eq_zero (x y : Hyperbolic V) {ξ : ℝ × V} (h : mink y.vec ξ = 0) :
    ambTransport x y ξ = ξ := by
  rw [ambTransport_apply, h, zero_div, zero_smul, add_zero]

end Hyperbolic

end Lemmata.ConstantCurvature
