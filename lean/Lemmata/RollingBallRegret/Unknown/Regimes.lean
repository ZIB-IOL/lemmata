module

public import Lemmata.RollingBallRegret.Unknown.Baseline
public import Lemmata.RollingBallRegret.Unknown.Units
public import Mathlib.Tactic

/-! Cases in which the full logarithmic rate follows from the planar law. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real
variable {T m : ℕ} {D L r C : ℝ}

theorem lower_of_baseline (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r)
    (hd : 2 * r ≤ D) (hc : 0 < C) (h : rate D L T m r ≤ C * baseline D L T) :
    LowerAt T m D L r 2 ((1 / (4 * C)) * rate D L T m r) := by
  apply (baseline_lower m ht hL hr hd).mono le_rfl
  calc
    _ ≤ 1 / (4 * C) * (C * baseline D L T) := by gcongr
    _ = baseline D L T / 4 := by field_simp
    _ ≤ _ := by
      have hD : 0 ≤ D := by linarith
      have hb : 0 ≤ baseline D L T := by unfold baseline; positivity
      have : √3 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact div_le_div_of_nonneg_left hb (by positivity) (by linarith)

theorem lower_ball (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hD : 0 < D) :
    LowerAt T m D L (D / 2) 2 (rate D L T m (D / 2) / (2 * √3)) := by
  rw [rate_ball]
  exact baseline_lower m ht hL (by positivity) (by linarith)

theorem rate_of_root_le (ht : 0 < T) (hm : 0 < m) (hL : 0 ≤ L) (hr : 0 < r)
    (hd : 2 * r ≤ D) (h : fourthRoot T m ≤ C * √m) :
    rate D L T m r ≤ (1 + C) * baseline D L T := by
  have hb := (penalty_bounds (fourthRoot_pos ht hm)
    (show r ∈ Set.Icc 0 (D / 2) from ⟨hr.le, by linarith⟩)).2
  have hp : penalty D (fourthRoot T m) r ≤ D * (C * √m) :=
    hb.trans (mul_le_mul (by linarith) h (fourthRoot_pos ht hm).le (by linarith))
  have hs : 0 < √m := by positivity
  have hh := mul_le_mul_of_nonneg_right hp (sqrt_nonneg ((T : ℝ) / m))
  rw [sqrt_div (by positivity), mul_assoc D, mul_assoc C, mul_div_cancel₀ _ hs.ne'] at hh
  rw [rate, baseline, sqrt_div (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh hL]

theorem lower_many_calls (ht : 0 < T) (hm : T ≤ m) (hL : 0 ≤ L) (hr : 0 < r)
    (hd : 2 * r ≤ D) : LowerAt T m D L r 2 (1 / 8 * rate D L T m r) := by
  have hz : fourthRoot T m ≤ 1 * √m := by
    simpa [fourthRoot, mul_comm] using (root_bounds ht hm).2.2
  have h := rate_of_root_le ht (ht.trans_le hm) hL hr hd hz
  convert lower_of_baseline m ht hL hr hd (by norm_num) h using 2
  norm_num

theorem root_mono (T : ℕ) {j : ℕ} (h : m ≤ j) : fourthRoot T m ≤ fourthRoot T j := by
  unfold fourthRoot
  gcongr

theorem lower_bounded_root (ht : 0 < T) (hm : 0 < m) (hL : 0 ≤ L) (hr : 0 < r)
    (hd : 2 * r ≤ D) (h : fourthRoot T m ≤ C) :
    LowerAt T m D L r 2 (1 / (4 * (1 + C)) * rate D L T m r) := by
  have hc := (fourthRoot_pos ht hm).trans_le h
  have hs : 1 ≤ √m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  exact lower_of_baseline m ht hL hr hd (by positivity) (rate_of_root_le ht hm hL hr hd
    (h.trans (le_mul_of_one_le_right hc.le hs)))

/-- Bound the logarithm by separating the scale of the horizon from the
radius. Here the number of padded slots is N = 2mT. -/
theorem log_large_radius {a z N : ℝ} (ha : 0 < a) (hz : 1 ≤ z)
    (hN : z ^ 4 ≤ 2 * N) (h : log (2 * N) ≤ a) :
    log (1 + a / 48 * z) ≤ 13 * (a / 48) := by
  have hz' : 0 < z := by linarith
  have hlog := (log_le_log (by positivity) hN).trans h
  rw [log_pow] at hlog
  norm_num at hlog
  have hu := log_le_log (by positivity : 0 < 1 + a / 48 * z)
    (show 1 + a / 48 * z ≤ (1 + a / 48) * z by linarith)
  rw [log_mul (by positivity) hz'.ne'] at hu
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + a / 48)]

theorem root_fourth (T m : ℕ) : fourthRoot T m ^ 4 = (m : ℝ) * T := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, root_sq, mul_pow, sq_sqrt (by positivity),
    sq_sqrt (by positivity)]

theorem rate_large_radius (ht : 0 < T) (hm : 0 < m) (hL : 0 ≤ L)
    (hr : 0 < r) (hd : 2 * r < D)
    (h : log (2 * ((2 * m * T : ℕ) : ℝ)) ≤ 48 * r / (D - 2 * r)) :
    rate D L T m r ≤ 14 * baseline D L T := by
  have hΔ : 0 < D - 2 * r := by linarith
  have hz : 1 ≤ fourthRoot T m :=
    Real.one_le_rpow (by exact_mod_cast (Nat.mul_pos hm ht)) (by norm_num)
  have he : 48 * r / (D - 2 * r) / 48 = r / (D - 2 * r) := by ring
  have hg := log_large_radius (by positivity) hz (by
    rw [root_fourth]
    push_cast
    nlinarith [show 0 ≤ (m : ℝ) * T by positivity]) h
  rw [he] at hg
  have hs : 1 ≤ √m := one_le_sqrt.mpr (by exact_mod_cast hm)
  rw [rate_eq ht hm hr hd.le, ← fourthRoot, baseline, sqrt_div (by positivity)]
  have hb : (D - 2 * r) ^ 2 / r * (√T / √m) *
      log (1 + r / (D - 2 * r) * fourthRoot T m) ≤ 13 * D * √T := by
    calc
      _ ≤ (D - 2 * r) ^ 2 / r * (√T / √m) * (13 * (r / (D - 2 * r))) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 13 * (D - 2 * r) * (√T / √m) := by field_simp
      _ ≤ 13 * D * √T := by
        have hd' : D - 2 * r ≤ D := by linarith
        have hl := div_le_self (sqrt_nonneg (T : ℝ)) hs
        gcongr
        linarith
  linarith only [mul_le_mul_of_nonneg_left hb hL]

theorem lower_large_radius (ht : 0 < T) (hm : 0 < m) (hL : 0 ≤ L)
    (hr : 0 < r) (hd : 2 * r < D)
    (h : log (2 * ((2 * m * T : ℕ) : ℝ)) ≤ 48 * r / (D - 2 * r)) :
    LowerAt T m D L r 2 (1 / 56 * rate D L T m r) := by
  have hc := rate_large_radius ht hm hL hr hd h
  convert lower_of_baseline m ht hL hr hd.le (by norm_num) hc using 2
  norm_num

end Lemmata.RollingBallRegret.Unknown
