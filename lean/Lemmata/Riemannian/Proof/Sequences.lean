module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two bounds for real sequences

Inexact methods allow an error of relative size `(t + c)⁻²` in step `t`. The analyses use that
the product of the factors `1 / (1 - (t + c)⁻²)` is bounded, with a closed form, and that the
sum of the numbers `(t + 2)⁻²` is at most `1`.
-/

namespace Lemmata.Riemannian

/-- The closed form of the product: for `c > 1`,
`∏_{t ≤ T} 1 / (1 - (t + c)⁻²) = c (c + T) / ((c - 1) (c + T + 1))`. -/
theorem prod_inv_one_sub_inv_sq {c : ℝ} (hc : 1 < c) (T : ℕ) :
    ∏ t ∈ Finset.range (T + 1), (1 - (((t : ℝ) + c) ^ 2)⁻¹)⁻¹ =
      c * (c + T) / ((c - 1) * (c + T + 1)) := by
  induction T with
  | zero =>
    have h1 : c - 1 ≠ 0 := by linarith
    have h2 : c + 1 ≠ 0 := by linarith
    have h3 : c ≠ 0 := by linarith
    have h4 : c ^ 2 - 1 ≠ 0 := by
      have : c ^ 2 - 1 = (c - 1) * (c + 1) := by ring
      rw [this]
      exact mul_ne_zero h1 h2
    simp only [zero_add, Finset.prod_range_one, Nat.cast_zero, add_zero]
    field_simp
    ring
  | succ T ih =>
    rw [Finset.prod_range_succ, ih]
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : c - 1 ≠ 0 := by linarith
    have h2 : c + (T : ℝ) + 1 ≠ 0 := by linarith
    have h3 : c + (T : ℝ) ≠ 0 := by linarith
    have h4 : c + (T : ℝ) + 2 ≠ 0 := by linarith
    have h5 : (((T + 1 : ℕ) : ℝ) + c) ^ 2 - 1 ≠ 0 := by
      have : (((T + 1 : ℕ) : ℝ) + c) ^ 2 - 1 = (c + T) * (c + T + 2) := by
        push_cast
        ring
      rw [this]
      exact mul_ne_zero h3 h4
    have h6 : ((T + 1 : ℕ) : ℝ) + c ≠ 0 := by
      push_cast
      linarith
    have e : (1 - ((((T + 1 : ℕ) : ℝ) + c) ^ 2)⁻¹)⁻¹ =
        (((T + 1 : ℕ) : ℝ) + c) ^ 2 / ((((T + 1 : ℕ) : ℝ) + c) ^ 2 - 1) := by
      field_simp
    rw [e]
    have e2 : (((T + 1 : ℕ) : ℝ) + c) ^ 2 - 1 = (c + T) * (c + T + 2) := by
      push_cast
      ring
    rw [e2]
    push_cast
    field_simp
    ring

/-- The product is at most `c / (c - 1)`. -/
theorem prod_inv_one_sub_inv_sq_le {c : ℝ} (hc : 1 < c) (T : ℕ) :
    ∏ t ∈ Finset.range (T + 1), (1 - (((t : ℝ) + c) ^ 2)⁻¹)⁻¹ ≤ c / (c - 1) := by
  rw [prod_inv_one_sub_inv_sq hc]
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h1 : 0 < c - 1 := by linarith
  have h2 : 0 < c + (T : ℝ) + 1 := by linarith
  rw [div_le_div_iff₀ (mul_pos h1 h2) h1]
  nlinarith [mul_pos (zero_lt_one.trans hc) h1]

/-- The partial sums of `(t + 2)⁻²` are at most `1 - 1 / (T + 1)`. -/
theorem sum_inv_add_two_sq_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 - 1 / ((T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : (((T : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / ((T : ℝ) + 1) - 1 / ((T : ℝ) + 2) := by
      rw [div_sub_div _ _ (by linarith) (by linarith), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    have e : (T : ℝ) + 1 + 1 = (T : ℝ) + 2 := by ring
    rw [e]
    linarith

/-- The sum of the numbers `(t + 2)⁻²` is at most `1`. -/
theorem sum_inv_add_two_sq_le_one (T : ℕ) :
    ∑ t ∈ Finset.range T, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 := by
  have h := sum_inv_add_two_sq_le T
  have h1 : (0 : ℝ) ≤ 1 / ((T : ℝ) + 1) := by positivity
  linarith

end Lemmata.Riemannian
