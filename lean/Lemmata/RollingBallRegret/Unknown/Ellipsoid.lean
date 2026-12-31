module

public import Lemmata.RollingBallRegret.Unknown.MeanSupport
public import Mathlib.Tactic

/-! Solid ellipsoid at the origin with transverse radii 24 and axial radius 1.
The coordinates are translated as in the disk construction. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Ellipsoid
open scoped RealInnerProductSpace
variable {n : ℕ} {e : Space n}

def stretch (e x : Space n) := (24 : ℝ) • x - (23 * ⟪e,x⟫) • e

theorem adjoint (e x y : Space n) : ⟪x,stretch e y⟫ = ⟪stretch e x,y⟫ := by
  simp only [stretch, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e x]
  ring

theorem axis (he : ‖e‖ = 1) (x : Space n) : ⟪e,stretch e x⟫ = ⟪e,x⟫ := by
  rw [stretch, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

theorem sq (he : ‖e‖ = 1) (x : Space n) :
    ‖stretch e x‖ ^ 2 = 576 * ‖x‖ ^ 2 - 575 * ⟪e,x⟫ ^ 2 := by
  rw [stretch, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e x, he, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

theorem ne (he : ‖e‖ = 1) {q : Space n} (hq : q ≠ 0) : stretch e q ≠ 0 := by
  intro h
  have hh := axis he q
  rw [h, inner_zero_right] at hh
  have hs := sq he q
  rw [h, norm_zero, ← hh] at hs
  nlinarith only [hs, sq_pos_of_pos (norm_pos_iff.mpr hq)]

theorem bound (he : ‖e‖ = 1) {x : Space n} (hx : ‖x‖ ≤ 1) :
    ‖stretch e x‖ ≤ 24 := by
  nlinarith only [sq he x, pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg ⟪e,x⟫,
    norm_nonneg (stretch e x)]

def point (e q : Space n) := stretch e (-(unitDirection (stretch e q)))

theorem unit_le (q : Space n) : ‖-unitDirection q‖ ≤ 1 := by
  by_cases h : q = 0
  · simp [h, unitDirection]
  rw [norm_neg, norm_unitDirection h]

theorem best (e q : Space n) {x : Space n} (hx : ‖x‖ ≤ 1) :
    ⟪q,point e q⟫ ≤ ⟪q,stretch e x⟫ := by
  rw [point, adjoint, adjoint e q x]
  simpa only [one_smul] using inner_ball_min (q := stretch e q) hx

theorem score (he : ‖e‖ = 1) {q : Space n} (hq : q ≠ 0) :
    ⟪q,point e q⟫ = -‖stretch e q‖ := by
  rw [point, adjoint, inner_neg_right, real_inner_comm (unitDirection _) _,
    inner_unitDirection (ne he hq)]

theorem continuous (he : ‖e‖ = 1) {q : Space n} (hq : q ≠ 0) :
    ContinuousAt (point e) q := by
  have h : ‖stretch e q‖ ≠ 0 := norm_ne_zero_iff.mpr (ne he hq)
  unfold point unitDirection stretch at *
  fun_prop (disch := assumption)

/-- No competing node in the radius-18 ball can tie at zero axial score. -/
theorem transverse (he : ‖e‖ = 1) {q x : Space n} (hq : q ≠ 0)
    (hp : ⟪q,e⟫ = 0) (hx : ‖x‖ ≤ 18) : ⟪q,point e q⟫ < ⟪q,x⟫ := by
  rw [score he hq]
  have hs : stretch e q = (24 : ℝ) • q := by simp [stretch, real_inner_comm q e, hp]
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have hi := (real_inner_le_norm q (-x)).trans (mul_le_mul_of_nonneg_left
    (by simpa using hx : ‖-x‖ ≤ 18) (norm_nonneg _))
  rw [inner_neg_right] at hi
  linarith [norm_pos_iff.mpr hq]

end Lemmata.RollingBallRegret.Unknown.Ellipsoid
end
