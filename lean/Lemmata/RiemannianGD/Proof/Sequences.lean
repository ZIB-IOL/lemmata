module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Linear rates for real sequences

A nonnegative sequence with `a (t + 1) ≤ q a t` is at most `q ^ t a 0`, and `(1 - q) ^ t a ≤ ε`
as soon as `q t ≥ log (a / ε)`.
-/

namespace Lemmata.RiemannianGD

/-- A nonnegative sequence that contracts by the factor `q` in every step is at most
`q ^ t a 0`. The factor may have any sign. -/
theorem geometric_bound {a : ℕ → ℝ} {q : ℝ} (h0 : ∀ t, 0 ≤ a t)
    (h : ∀ t, a (t + 1) ≤ q * a t) (t : ℕ) : a t ≤ q ^ t * a 0 := by
  rcases le_or_gt 0 q with hq | hq
  · induction t with
    | zero => simp
    | succ t ih =>
      calc a (t + 1) ≤ q * a t := h t
        _ ≤ q * (q ^ t * a 0) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (t + 1) * a 0 := by ring
  · have ha0 : a 0 = 0 := by
      refine le_antisymm ?_ (h0 0)
      by_contra hpos
      rw [not_le] at hpos
      have h1 := h 0
      have h2 := h0 1
      have h3 := mul_neg_of_neg_of_pos hq hpos
      linarith
    have hz : ∀ t, a t = 0 := by
      intro t
      induction t with
      | zero => exact ha0
      | succ t ih =>
        have h1 := h t
        rw [ih, mul_zero] at h1
        exact le_antisymm h1 (h0 _)
    rw [hz t, ha0, mul_zero]

/-- **From a contraction to a number of steps.** For `0 < q ≤ 1`, `(1 - q) ^ t a ≤ ε` as soon
as `q t ≥ log (a / ε)`. -/
theorem pow_mul_le_of_log_le {q a ε : ℝ} (hq1 : q ≤ 1) (ha : 0 < a) (hε : 0 < ε) {t : ℕ}
    (ht : Real.log (a / ε) ≤ q * t) : (1 - q) ^ t * a ≤ ε := by
  have h1 : (1 - q) ^ t ≤ Real.exp (-q) ^ t :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) t
  have h2 : Real.exp (-q) ^ t = Real.exp (-(q * t)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have h3 : Real.exp (-(q * t)) ≤ ε / a := by
    rw [← Real.exp_log (div_pos hε ha)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_div hε.ne' ha.ne']
    rw [Real.log_div ha.ne' hε.ne'] at ht
    linarith
  calc (1 - q) ^ t * a ≤ ε / a * a :=
        mul_le_mul_of_nonneg_right (h1.trans (h2.le.trans h3)) ha.le
    _ = ε := div_mul_cancel₀ ε ha.ne'

end Lemmata.RiemannianGD
