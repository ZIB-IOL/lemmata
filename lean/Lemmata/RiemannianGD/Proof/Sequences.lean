module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Lemmata.Riemannian.Proof.Sequences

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

/-! ### Inexact proximal steps -/

open Lemmata.Riemannian in
/-- The products of the factors `1 / (1 - (i + 2)⁻²)` are at most `2`. -/
theorem prod_inv_le_two (t : ℕ) :
    ∏ i ∈ Finset.range t, (1 - (((i : ℝ) + 2) ^ 2)⁻¹)⁻¹ ≤ 2 := by
  rcases t with _ | T
  · simp
  · have h := prod_inv_one_sub_inv_sq_le (c := 2) (by norm_num) T
    have e : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rwa [e] at h

/-- The tolerance `(t + 2)⁻²` is at most `1 / 4`. -/
theorem inv_add_two_sq_le (t : ℕ) : (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / 4 := by
  have h4 : (4 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
  rw [one_div]
  exact inv_anti₀ (by norm_num) h4

/-- **Inexact proximal steps, convex case.** Let `a t ≥ 0` with `a 0 ≤ R²`, and let
`0 ≤ g t` and `2 η g t + (1 - (t + 2)⁻²) a (t + 1) ≤ a t` hold whenever `a t ≤ 2 R²`. Then
`a t ≤ 2 R²` for all `t`, and `2 η (g 0 + … + g (t - 1)) + a t ≤ 3 R²`. -/
theorem inexact_prox_convex {a g : ℕ → ℝ} {η R : ℝ} (ha : ∀ t, 0 ≤ a t) (hη : 0 ≤ η)
    (h0 : a 0 ≤ R ^ 2)
    (hstep : ∀ t, a t ≤ 2 * R ^ 2 →
      0 ≤ g t ∧ 2 * η * g t + (1 - (((t : ℝ) + 2) ^ 2)⁻¹) * a (t + 1) ≤ a t) (t : ℕ) :
    a t ≤ 2 * R ^ 2 ∧ 2 * η * ∑ i ∈ Finset.range t, g i + a t ≤ 3 * R ^ 2 := by
  have hpos : ∀ i : ℕ, 0 < 1 - (((i : ℝ) + 2) ^ 2)⁻¹ := fun i => by
    have := inv_add_two_sq_le i
    linarith
  have hbound : ∀ t, a t ≤ (∏ i ∈ Finset.range t, (1 - (((i : ℝ) + 2) ^ 2)⁻¹)⁻¹) * a 0 →
      a t ≤ 2 * R ^ 2 := fun t h => by
    have h1 := mul_le_mul (prod_inv_le_two t) h0 (ha 0) zero_le_two
    linarith
  have hP : ∀ t, a t ≤ (∏ i ∈ Finset.range t, (1 - (((i : ℝ) + 2) ^ 2)⁻¹)⁻¹) * a 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨hg, h1⟩ := hstep t (hbound t ih)
      have h2 : (1 - (((t : ℝ) + 2) ^ 2)⁻¹) * a (t + 1) ≤ a t := by
        nlinarith [mul_nonneg hη hg]
      rw [Finset.prod_range_succ, mul_right_comm]
      have h3 : a (t + 1) ≤ a t * (1 - (((t : ℝ) + 2) ^ 2)⁻¹)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (hpos t)]
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right ih (inv_pos.mpr (hpos t)).le)
  have hb : ∀ t, a t ≤ 2 * R ^ 2 := fun t => hbound t (hP t)
  refine ⟨hb t, ?_⟩
  have hsum : ∀ t, 2 * η * ∑ i ∈ Finset.range t, g i + a t ≤
      R ^ 2 + 2 * R ^ 2 * ∑ i ∈ Finset.range t, (((i : ℝ) + 2) ^ 2)⁻¹ := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      obtain ⟨-, h1⟩ := hstep t (hb t)
      have h2 : (((t : ℝ) + 2) ^ 2)⁻¹ * a (t + 1) ≤ (((t : ℝ) + 2) ^ 2)⁻¹ * (2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left (hb (t + 1)) (by positivity)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
  have h1 := hsum t
  have h2 := Lemmata.Riemannian.sum_inv_add_two_sq_le_one t
  nlinarith [sq_nonneg R]

/-- **Inexact proximal steps, strongly convex case.** Let `a t ≥ 0` with `a 0 ≤ R²`, let
`q ≥ 0`, and let `0 ≤ g t` and `2 η g t + (1 + q) a (t + 1) ≤ a t` hold whenever
`a t ≤ 2 R²`. Then both hold for all `t`, and `a t ≤ a 0 / (1 + q) ^ t`. -/
theorem inexact_prox_linear {a g : ℕ → ℝ} {η R q : ℝ} (ha : ∀ t, 0 ≤ a t) (hη : 0 ≤ η)
    (hq : 0 ≤ q) (h0 : a 0 ≤ R ^ 2)
    (hstep : ∀ t, a t ≤ 2 * R ^ 2 → 0 ≤ g t ∧ 2 * η * g t + (1 + q) * a (t + 1) ≤ a t)
    (t : ℕ) :
    (0 ≤ g t ∧ 2 * η * g t + (1 + q) * a (t + 1) ≤ a t) ∧ a t ≤ a 0 / (1 + q) ^ t := by
  have hq1 : 0 < 1 + q := by linarith
  have hle : ∀ t, a t ≤ a 0 / (1 + q) ^ t → a t ≤ 2 * R ^ 2 := fun t h => by
    have h1 : a 0 / (1 + q) ^ t ≤ a 0 := div_le_self (ha 0) (one_le_pow₀ (by linarith))
    nlinarith [sq_nonneg R]
  have hP : ∀ t, a t ≤ a 0 / (1 + q) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨hg, h1⟩ := hstep t (hle t ih)
      have h2 : (1 + q) * a (t + 1) ≤ a t := by nlinarith [mul_nonneg hη hg]
      rw [pow_succ, ← div_div, le_div_iff₀ hq1]
      linarith
  exact ⟨hstep t (hle t (hP t)), hP t⟩

/-- **From a contraction factor `1 / (1 + q)` to a number of steps.** For `q > 0`,
`a / (1 + q) ^ t ≤ ε` as soon as `t ≥ (1 + 1 / q) log (a / ε)`. -/
theorem div_pow_le_of_log_le {q a ε : ℝ} (hq : 0 < q) (ha : 0 < a) (hε : 0 < ε) {t : ℕ}
    (ht : (1 + 1 / q) * Real.log (a / ε) ≤ t) : a / (1 + q) ^ t ≤ ε := by
  have hq1 : 0 < 1 + q := by linarith
  have e1 : 1 - q / (1 + q) = (1 + q)⁻¹ := by field_simp; ring
  have h1 : Real.log (a / ε) ≤ q / (1 + q) * t := by
    have h2 := mul_le_mul_of_nonneg_left ht (div_pos hq hq1).le
    have e2 : q / (1 + q) * ((1 + 1 / q) * Real.log (a / ε)) = Real.log (a / ε) := by
      field_simp
      ring
    rwa [e2] at h2
  have h3 := pow_mul_le_of_log_le (q := q / (1 + q)) ((div_le_one hq1).mpr (by linarith)) ha hε
    h1
  rw [e1, inv_pow] at h3
  rwa [div_eq_inv_mul]

end Lemmata.RiemannianGD
