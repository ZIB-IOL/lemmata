module

public import Lemmata.RollingBallRegret.Unknown.Regimes
public import Mathlib.Tactic

/-! Parameters for the tagged construction in units of Δ/48. N counts
the padded slots, including the first group and the gaps before plays. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real

structure LowerUnits (T m : ℕ) (C : ℝ) where
  ht : 0 < T
  hm : 0 < m
  floor : 3 ≤ C
  large : C ≤ fourthRoot T (2 * m)
  a : ℝ
  pos : 0 < a
  small : a ≤ log (2 * ((2 * m * T : ℕ) : ℝ))

namespace LowerUnits
variable {T m : ℕ} {C : ℝ} (U : LowerUnits T m C)

def slots (T m : ℕ) := 2 * m * T
noncomputable def σ (T m : ℕ) := 1 / √(slots T m)
noncomputable def A := max U.a (C / fourthRoot T (2 * m))
noncomputable def d := min U.A 1
noncomputable def J := 1 + log (U.d ^ 2 / σ T m)
noncomputable def payoff := T * σ T m * U.J / U.A

theorem σ_eq (T m : ℕ) : σ T m = 1 / fourthRoot T (2 * m) ^ 2 := by
  rw [σ, slots, Nat.cast_mul, sqrt_mul (by positivity), root_sq]

theorem time_units (ht : 0 < T) (hm : 0 < m) :
    √((T : ℝ) / m) ≤ 2 * (T * σ T m) := by
  have he : √((T : ℝ) / m) = √2 * (T * σ T m) := by
    rw [σ, slots, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, sqrt_mul (by positivity),
      sqrt_mul (by positivity), sqrt_div (by positivity)]
    field_simp
    rw [sq_sqrt (by positivity)]
  have hs : 0 ≤ σ T m := by unfold σ; positivity
  exact he.le.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by positivity))

theorem A_pos : 0 < U.A := U.pos.trans_le (le_max_left ..)
theorem d_pos : 0 < U.d := lt_min U.A_pos zero_lt_one

theorem J_eq : U.J = 1 + 2 * log (U.d * fourthRoot T (2 * m)) := by
  rw [J, σ_eq, one_div, div_inv_eq_mul, ← mul_pow, log_pow]
  norm_num

theorem floor_le : C ≤ U.d * fourthRoot T (2 * m) := by
  have hz := fourthRoot_pos U.ht (show 0 < 2 * m by have := U.hm; omega)
  rw [← div_le_iff₀ hz]
  exact le_min (le_max_right ..) ((div_le_iff₀ hz).mpr (by simpa using U.large))

theorem J_lower : 1 + 2 * log C ≤ U.J := by
  rw [J_eq]
  have hc : 0 < C := by linarith [U.floor]
  gcongr
  exact U.floor_le

theorem one_le_J : 1 ≤ U.J := by
  have := log_nonneg (show 1 ≤ C by linarith [U.floor])
  linarith [U.J_lower]

theorem payoff_pos : 0 < U.payoff := by
  have := U.A_pos
  have : 0 < U.J := zero_lt_one.trans_le U.one_le_J
  have := U.ht
  have := U.hm
  unfold payoff σ slots
  positivity

theorem A_le : U.A ≤ log (2 * (slots T m : ℝ)) := by
  have hz : 3 ≤ fourthRoot T (2 * m) := U.floor.trans U.large
  have hz' : 0 < fourthRoot T (2 * m) := by linarith
  apply max_le U.small
  have h : (2 : ℝ) ^ 4 ≤ 2 * (slots T m : ℝ) := by
    have hg := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : 2 ≤ fourthRoot T (2 * m)) 4
    rw [root_fourth] at hg
    unfold slots
    rw [Nat.cast_mul]
    linarith
  have hh := log_le_log (by norm_num) h
  rw [log_pow] at hh
  norm_num at hh
  unfold slots at hh
  have h2 := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h2
  exact ((div_le_iff₀ hz').mpr (by simpa using U.large) :
    C / fourthRoot T (2 * m) ≤ 1).trans (by linarith)

private theorem log_small (h : U.a ≤ 1) :
    log (1 + U.a / 48 * fourthRoot T m) ≤ U.J := by
  let z := fourthRoot T (2 * m)
  have hz : fourthRoot T m ≤ z := root_mono T (by omega)
  have hd : U.a ≤ U.d := le_min (le_max_left ..) h
  have hp := U.pos
  have hz' := fourthRoot_pos U.ht U.hm
  have hdz : 1 ≤ U.d * z := by linarith [U.floor, show C ≤ U.d * z from U.floor_le]
  have hprod : U.a * fourthRoot T m ≤ U.d * z := mul_le_mul hd hz hz'.le U.d_pos.le
  have hh := log_le_log (by positivity : 0 < 1 + U.a / 48 * fourthRoot T m)
    (show 1 + U.a / 48 * fourthRoot T m ≤ 2 * (U.d * z) by linarith)
  rw [log_mul (by norm_num) (by linarith)] at hh
  rw [J_eq]
  change _ ≤ 1 + 2 * log (U.d * z)
  linarith [log_nonneg hdz, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log_big (h : 1 ≤ U.a) :
    log (1 + U.a / 48 * fourthRoot T m) ≤ 3 * U.J := by
  let z := fourthRoot T (2 * m)
  have hz : fourthRoot T m ≤ z := root_mono T (by omega)
  have hz' := fourthRoot_pos U.ht U.hm
  have h1 : 1 ≤ z := by linarith [U.floor, show C ≤ z from U.large]
  have he : (slots T m : ℝ) = z ^ 4 := by rw [slots, Nat.cast_mul, ← root_fourth]
  have hp := U.pos
  have hn : 0 < 2 * (slots T m : ℝ) := by rw [he]; positivity
  have ha : U.a ≤ 2 * z ^ 4 := by
    rw [← he]
    exact U.small.trans ((log_le_sub_one_of_pos hn).trans (by linarith))
  have hb : U.a * fourthRoot T m ≤ 2 * z ^ 4 * z := by gcongr
  have h5 : 1 ≤ z ^ 5 := one_le_pow₀ h1
  have hh := log_le_log (by positivity : 0 < 1 + U.a / 48 * fourthRoot T m)
    (show 1 + U.a / 48 * fourthRoot T m ≤ 2 * z ^ 5 by linarith)
  rw [log_mul (by norm_num) (by positivity), log_pow] at hh
  norm_num at hh
  have hd : U.d = 1 := min_eq_right (h.trans (le_max_left ..))
  rw [J_eq, hd, one_mul]
  change _ ≤ 3 * (1 + 2 * log z)
  linarith [log_nonneg h1, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- A single comparison covers the floor, interior and capped transverse
scale, without altering the evaluated radius. -/
theorem logarithm :
    log (1 + U.a / 48 * fourthRoot T m) / U.a ≤ C * U.J / U.A := by
  have hp := U.pos
  have hz := fourthRoot_pos U.ht U.hm
  have hz' : fourthRoot T m ≤ fourthRoot T (2 * m) := root_mono T (by omega)
  have hc : 0 < C := by linarith [U.floor]
  have hj : 0 < U.J := zero_lt_one.trans_le U.one_le_J
  rcases le_total (C / fourthRoot T (2 * m)) U.a with h | h
  · rw [A, max_eq_left h]
    apply div_le_div_of_nonneg_right _ hp.le
    apply le_trans _ (mul_le_mul_of_nonneg_right U.floor hj.le)
    rcases le_total U.a 1 with ha | ha
    · linarith [U.log_small ha]
    exact U.log_big ha
  · have hz2 := hz.trans_le hz'
    rw [A, max_eq_right h, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ hc.ne']
    rw [div_le_iff₀ hp]
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < 1 + U.a / 48 * fourthRoot T m)
    have hh := mul_le_mul_of_nonneg_right
      (hz'.trans (le_mul_of_one_le_left hz2.le U.one_le_J)) hp.le
    linarith [mul_pos hp hz]

end LowerUnits
end Lemmata.RollingBallRegret.Unknown
