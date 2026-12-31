module

public import Lemmata.RollingBallRegret.Unknown.Regimes
public import Mathlib.Tactic

/-! Compare the radius-dependent rate to the call-budget formula
at fixed r/D. The lower comparison holds even for m > T. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown
open Real
variable {T m : ℕ} {D L ρ a : ℝ}

namespace Ratio

theorem log_lower (ht : 0 < T) (hm : 0 < m) (ha : 0 < a) :
    min 1 a / 5 * log (2 * T) ≤ log (1 + a * fourthRoot T m) := by
  let z := fourthRoot T m
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hm ht) (by norm_num)
  have hz' : 0 < z := by linarith
  have he : (T : ℝ) ≤ z ^ 4 := by
    rw [show z ^ 4 = (m : ℝ) * T from root_fourth T m]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)
  have hl : log (2 * T) ≤ 5 * log (1 + z) := by
    have hh : 2 * (T : ℝ) ≤ (1 + z) ^ 5 := by
      rw [pow_succ']
      exact mul_le_mul (by linarith) (he.trans (by gcongr; linarith)) (by positivity) (by positivity)
    simpa [log_pow] using log_le_log (by positivity) hh
  have h : min 1 a * log (1 + z) ≤ log (1 + a * z) := by
    rcases le_total 1 a with h | h
    · rw [min_eq_left h, one_mul]
      exact log_le_log (by positivity) (by linarith [le_mul_of_one_le_left hz'.le h])
    rw [min_eq_right h]
    have h' := logRatio_anti (show 0 ≤ a * z by positivity) hz'.le
      (mul_le_of_le_one_left hz'.le h)
    rw [logRatio, logRatio, ite_eq_right hz'.ne', ite_eq_right (mul_pos ha hz').ne'] at h'
    field_simp at h'
    simpa only [mul_comm _ a] using h'
  apply le_trans _ h
  linarith only [mul_le_mul_of_nonneg_left hl (le_min zero_le_one ha.le)]

theorem log_upper (ht : 0 < T) (hm : 0 < m) (hmt : m ≤ T) (ha : 0 < a) :
    log (1 + a * fourthRoot T m) ≤ (2 * a + 1) * log (2 * T) := by
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have hz : fourthRoot T m ≤ (T : ℝ) := by
    have hh := root_mono T hmt
    have hs : √(T : ℝ) ≤ T := sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ ht' (by decide)⟩
    exact hh.trans ((root_bounds ht (le_refl T)).2.2.trans hs)
  have := fourthRoot_pos ht hm
  have h1 := log_le_log (by positivity : 0 < 1 + a * fourthRoot T m)
    (show 1 + a * fourthRoot T m ≤ (1 + a) * T by nlinarith)
  rw [log_mul (by positivity) (by positivity)] at h1
  have h2 := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h2
  have h3 := log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 2 * T by linarith)
  have h4 := log_le_log (by positivity : (0 : ℝ) < T)
    (show (T : ℝ) ≤ 2 * T by linarith)
  nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + a)]

theorem rate_ratio (ht : 0 < T) (hm : 0 < m) (hD : 0 < D) (hρ : 0 < ρ) (hd : 2 * ρ < 1) :
    rate D L T m (ρ * D) = baseline D L T *
      (1 + (1 - 2 * ρ) ^ 2 / ρ * log (1 + ρ / (1 - 2 * ρ) * fourthRoot T m) / √m) := by
  have hd' : 2 * (ρ * D) < D := by nlinarith
  have h : 0 < 1 - 2 * ρ := by linarith
  rw [rate_eq ht hm (by positivity) hd'.le, ← fourthRoot, sqrt_div (by positivity), baseline,
    show D - 2 * (ρ * D) = (1 - 2 * ρ) * D by ring, mul_div_mul_right _ _ hD.ne']
  field_simp

/-- Constants are chosen before the diameter, gradient bound, horizon
and number of calls. -/
theorem compare (hρ : 0 < ρ) (hd : 2 * ρ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L : ℝ, 0 < D → 0 < L →
        c * (baseline D L T * (1 + log (2 * T) / √m)) ≤ rate D L T m (ρ * D) ∧
        rate D L T m (ρ * D) ≤ C * (baseline D L T * (1 + log (2 * T) / √m)) := by
  let a := ρ / (1 - 2 * ρ)
  let d := (1 - 2 * ρ) ^ 2 / ρ
  have hw : 0 < 1 - 2 * ρ := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hd' : 0 < d := by unfold d; positivity
  let c := min 1 (d * (min 1 a / 5))
  let C := max 2 (d * (2 * a + 1))
  have hc : 0 < c := by unfold c; positivity
  have hC : 2 ≤ C := le_max_left ..
  refine ⟨c, C, hc, by linarith, ?_⟩
  intro T m ht hm D L hD hL
  have hb : 0 < baseline D L T := by unfold baseline; positivity
  have hl := log_nonneg (show (1 : ℝ) ≤ 2 * T by
    linarith [show (1 : ℝ) ≤ T by exact_mod_cast ht])
  constructor
  · rw [rate_ratio ht hm hD hρ hd, mul_left_comm, mul_add c, mul_one, ← mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply add_le_add (show c ≤ 1 from min_le_left ..)
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) hl).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_lower ht hm ha) hd'.le
  rw [mul_left_comm]
  rcases le_total m T with hmt | hmt
  · rw [rate_ratio ht hm hD hρ hd, mul_add C, mul_one, ← mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply add_le_add (by linarith)
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply (mul_le_mul_of_nonneg_left (log_upper ht hm hmt ha) hd'.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hl
  have hz : fourthRoot T m ≤ 1 * √m := by
    simpa [fourthRoot, mul_comm] using (root_bounds ht hmt).2.2
  apply (rate_of_root_le ht hm hL.le (by positivity : 0 < ρ * D)
    (show 2 * (ρ * D) ≤ D by nlinarith) hz).trans
  rw [mul_comm (1 + 1 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hb.le
  exact le_trans (by linarith : 1 + 1 ≤ C) (le_mul_of_one_le_right (by linarith)
    (le_add_of_nonneg_right (div_nonneg hl (sqrt_nonneg _))))

end Ratio
end Lemmata.RollingBallRegret.Unknown
