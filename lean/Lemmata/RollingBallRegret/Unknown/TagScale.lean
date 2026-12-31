module

public import Lemmata.RollingBallRegret.Unknown.TagLaw
public import Mathlib.Tactic

/-! The sign space has dimension N⁵. The existing lower-unit floor
lets us enforce all large-N comparisons through the same constant C. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Real LowerUnits
variable {T m : ℕ} {C : ℝ} (U : LowerUnits T m C)

/-- N^(-5/4), expressed using the same fourth root as the rate. -/
def tolerance (T m : ℕ) := 1 / ((slots T m : ℝ) * fourthRoot T (2 * m))

theorem tolerance_exponent :
    ((slots T m ^ 5 : ℕ) : ℝ) * tolerance T m ^ 2 / 2 =
      (slots T m : ℝ) ^ 2 * fourthRoot T (2 * m) ^ 2 / 2 := by
  rw [Nat.cast_pow, tolerance, slots_root]
  by_cases h : fourthRoot T (2 * m) = 0
  · simp [h]
  field_simp

include U
private theorem log_small (hC : 10000000 ^ 2 ≤ C) :
    log (3 * (slots T m : ℝ)) ≤ fourthRoot T (2 * m) / 1000000 := by
  let z := fourthRoot T (2 * m)
  have hz : (10000000 : ℝ) ^ 2 ≤ z := hC.trans U.large
  have hp : 0 < z := by linarith
  have hs : 10000000 ≤ √z := (le_sqrt (by norm_num) hp.le).mpr hz
  have he : (slots T m : ℝ) = (√z) ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, sq_sqrt hp.le, slots_root]
  rw [he, log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  change _ ≤ z / 1000000
  nlinarith [sq_sqrt hp.le, log_le_sub_one_of_pos (sqrt_pos_of_pos hp),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

theorem tolerance_accurate (hC : 10000000 ^ 2 ≤ C) : Accuracy U (tolerance T m) := by
  have hn := slots_pos U.ht U.hm
  have hz := hC.trans U.large
  have hp := zero_lt_one.trans_le U.root_ge
  have ha := U.A_le.trans ((log_le_log (by positivity : 0 < 2 * (slots T m : ℝ))
    (show 2 * (slots T m : ℝ) ≤ 3 * slots T m by linarith)).trans (log_small U hC))
  unfold tolerance
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith
  rw [step_sq]
  field_simp
  linarith

/-- The hidden-tag comparison tolerates an extra score error of 8τ⁵
from changing both private heights. -/
theorem tolerance_margin (hC : 10000000 ^ 2 ≤ C) :
    2 * U.A * (3 * tolerance T m + 8 * τ T m ^ 5) < τ T m ^ 2 := by
  have hn := slots_pos U.ht U.hm
  have hp := zero_lt_one.trans_le U.root_ge
  have ha := U.A_le.trans ((log_le_log (by positivity : 0 < 2 * (slots T m : ℝ))
    (show 2 * (slots T m : ℝ) ≤ 3 * slots T m by linarith)).trans (log_small U hC))
  have hs : 8 * τ T m ^ 5 ≤ tolerance T m := by
    rw [τ, σ_eq, tolerance, slots_root]
    field_simp
    linarith [U.root_ge, le_self_pow₀ U.root_ge (by decide : (5 : ℕ) ≠ 0)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hs _)
    (by have := U.A_pos; positivity : 0 ≤ 2 * U.A))
  rw [step_sq, tolerance]
  field_simp
  linarith

/-- Enough for the pair union bound and, separately, twice the number
of tests times N, to pay for conditioning and an exceptional mass 1/N. -/
theorem tolerance_budget (hC : 10000000 ^ 2 ≤ C) :
    4 * ((slots T m : ℝ) * Fintype.card (Name U)) ^ 2 ≤
      exp (((slots T m ^ 5 : ℕ) : ℝ) * tolerance T m ^ 2 / 2) := by
  let N := (slots T m : ℝ)
  let z := fourthRoot T (2 * m)
  let Q := (Fintype.card (Name U) : ℝ)
  have hn : 1 ≤ N := by unfold N; exact_mod_cast slots_pos U.ht U.hm
  have hp : 0 < N := by linarith
  have hz : 1 ≤ z := U.root_ge
  have hlog : log (3 * N) ≤ z / 1000000 := log_small U hC
  have hl : log (2 * N) ≤ z / 1000000 :=
    (log_le_log (by positivity) (show 2 * N ≤ 3 * N by linarith)).trans hlog
  have hq : log Q ≤ 100000 * N ^ 2 * (z / 1000000) := by
    apply (log_names U).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (log_le_log (by positivity) (show N + 2 ≤ 3 * N by linarith)).trans hlog
  rw [tolerance_exponent]
  change 4 * (N * Q) ^ 2 ≤ exp (N ^ 2 * z ^ 2 / 2)
  by_cases h : Q = 0
  · rw [h]; simpa using (exp_pos (N ^ 2 * z ^ 2 / 2)).le
  have hQ : 0 < Q := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)
  rw [show 4 * (N * Q) ^ 2 = (2 * N * Q) ^ 2 by ring, ← log_le_iff_le_exp (by positivity),
    log_pow, log_mul (by positivity) hQ.ne']
  push_cast
  have hz' : z ≤ N ^ 2 * z := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hn)
  have hz'' : N ^ 2 * z ≤ N ^ 2 * z ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide)) (sq_nonneg N)
  linarith only [hl, hq, hz', hz'', hz]

end Lemmata.RollingBallRegret.Unknown.Tree
