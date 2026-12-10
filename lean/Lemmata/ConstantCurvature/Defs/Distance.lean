module

public import Lemmata.ConstantCurvature.Defs.Minkowski
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section

/-!
# The hyperbolic distance

The distance of two points `x`, `y` of the hyperboloid is `arcosh (-mink x y)`. The triangle
inequality is the Cauchy–Schwarz inequality in the tangent space at the middle point.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Hyperbolic

/-- The hyperbolic distance, `arcosh (-mink x y)`, before the metric space structure. -/
noncomputable def hdist (x y : Hyperbolic V) : ℝ := Real.arcosh (-mink x.vec y.vec)

theorem one_le_neg_mink (x y : Hyperbolic V) : 1 ≤ -mink x.vec y.vec := by
  linarith [mink_vec_le x y]

theorem cosh_hdist (x y : Hyperbolic V) : Real.cosh (hdist x y) = -mink x.vec y.vec :=
  Real.cosh_arcosh (one_le_neg_mink x y)

theorem hdist_nonneg (x y : Hyperbolic V) : 0 ≤ hdist x y :=
  Real.arcosh_nonneg (one_le_neg_mink x y)

theorem hdist_self (x : Hyperbolic V) : hdist x x = 0 := by
  rw [hdist, mink_vec_self, neg_neg, Real.arcosh_zero]

theorem hdist_comm (x y : Hyperbolic V) : hdist x y = hdist y x := by
  rw [hdist, hdist, mink_comm]

theorem eq_of_hdist_eq_zero {x y : Hyperbolic V} (h : hdist x y = 0) : x = y := by
  have h1 := (Real.arcosh_eq_zero_iff (one_le_neg_mink x y)).mp h
  exact eq_of_mink_vec x y (by linarith)

theorem sinh_hdist_sq (x y : Hyperbolic V) :
    Real.sinh (hdist x y) ^ 2 = mink x.vec y.vec ^ 2 - 1 := by
  rw [Real.sinh_sq, cosh_hdist]
  ring

/-- The triangle inequality. -/
theorem hdist_triangle (x y z : Hyperbolic V) : hdist x z ≤ hdist x y + hdist y z := by
  obtain ⟨a, ha⟩ : ∃ a, a = hdist x y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = hdist y z := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ hdist_nonneg x y
  have hb0 : 0 ≤ b := hb ▸ hdist_nonneg y z
  have hA : mink y.vec x.vec = -Real.cosh a := by
    rw [ha, cosh_hdist, mink_comm]
    ring
  have hB : mink y.vec z.vec = -Real.cosh b := by
    rw [hb, cosh_hdist]
    ring
  -- the components of `x` and `z` in the tangent space at `y`
  have h1 : mink y.vec (x.vec - Real.cosh a • y.vec) = 0 := by
    rw [mink_sub_right, mink_smul_right, mink_vec_self, hA]
    ring
  have h2 : mink y.vec (z.vec - Real.cosh b • y.vec) = 0 := by
    rw [mink_sub_right, mink_smul_right, mink_vec_self, hB]
    ring
  have h3 : mink (x.vec - Real.cosh a • y.vec) (z.vec - Real.cosh b • y.vec) =
      mink x.vec z.vec + Real.cosh a * Real.cosh b := by
    simp only [mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, mink_vec_self,
      mink_comm x.vec y.vec, hA, hB]
    ring
  have h4 : mink (x.vec - Real.cosh a • y.vec) (x.vec - Real.cosh a • y.vec) =
      Real.sinh a ^ 2 := by
    simp only [mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, mink_vec_self,
      mink_comm x.vec y.vec, hA, Real.sinh_sq]
    ring
  have h5 : mink (z.vec - Real.cosh b • y.vec) (z.vec - Real.cosh b • y.vec) =
      Real.sinh b ^ 2 := by
    simp only [mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, mink_vec_self,
      mink_comm z.vec y.vec, hB, Real.sinh_sq]
    ring
  have h6 := mink_mul_mink_le y h1 h2
  rw [h3, h4, h5] at h6
  have hsa : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha0
  have hsb : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb0
  have h7 : Real.cosh (hdist x z) ≤ Real.cosh (a + b) := by
    rw [cosh_hdist, Real.cosh_add]
    nlinarith [mul_nonneg hsa hsb]
  have h8 := Real.cosh_le_cosh.mp h7
  rwa [abs_of_nonneg (hdist_nonneg x z), abs_of_nonneg (add_nonneg ha0 hb0), ha, hb] at h8

/-- **Hyperbolic space is a metric space**, with the distance `arcosh (-mink x y)`. -/
noncomputable instance metricSpace : MetricSpace (Hyperbolic V) where
  dist x y := Real.arcosh (-mink x.vec y.vec)
  dist_self := hdist_self
  dist_comm := hdist_comm
  dist_triangle := hdist_triangle
  eq_of_dist_eq_zero := eq_of_hdist_eq_zero

theorem dist_eq (x y : Hyperbolic V) : dist x y = Real.arcosh (-mink x.vec y.vec) := rfl

/-- **The distance of two points**: `cosh d(x, y) = -mink x y`. -/
theorem cosh_dist (x y : Hyperbolic V) : Real.cosh (dist x y) = -mink x.vec y.vec :=
  cosh_hdist x y

theorem mink_vec_vec (x y : Hyperbolic V) : mink x.vec y.vec = -Real.cosh (dist x y) := by
  rw [cosh_dist]
  ring

theorem sinh_dist_nonneg (x y : Hyperbolic V) : 0 ≤ Real.sinh (dist x y) :=
  Real.sinh_nonneg_iff.mpr dist_nonneg

theorem sinh_dist_ne {x y : Hyperbolic V} (h : dist x y ≠ 0) : Real.sinh (dist x y) ≠ 0 :=
  (Real.sinh_pos_iff.mpr (lt_of_le_of_ne dist_nonneg (Ne.symm h))).ne'

end Hyperbolic

end Lemmata.ConstantCurvature
