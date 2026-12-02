module

public import Lemmata.AverageCaseSTAB.Proof.RandomLower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Estimates for the lower bounds for the random graph

Tools for choosing the gadget in terms of `n` and `p`: the size `t` is the ceiling of the target
exponent plus three, which absorbs the `- 2` of the gadget lemma; the probability of failure is
at most `2 g²`; and the ratio `g` is bounded through bounds on the number of vertices and on
the power of `p`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

/-! ### Real estimates -/

/-- The gadget of size `⌈y⌉ + 3` gives the bound `(3/2) ^ y`. -/
theorem rpow_le_pow_ceil_sub {y : ℝ} (hy : 0 ≤ y) :
    (3 / 2 : ℝ) ^ y ≤ (3 / 2 : ℝ) ^ (⌈y⌉₊ + 3) - 2 := by
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have h2 : (3 / 2 : ℝ) ^ y ≤ (3 / 2 : ℝ) ^ ⌈y⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil y)
  rw [pow_add]
  norm_num
  linarith

/-- The size `⌈y⌉ + 3` is at most `y + 4`. -/
theorem ceil_add_three_le {y : ℝ} (hy : 0 ≤ y) : ((⌈y⌉₊ + 3 : ℕ) : ℝ) ≤ y + 4 := by
  have h := Nat.ceil_lt_add_one hy
  push_cast
  linarith

/-- `exp (1/2) ≤ 2`. -/
theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
  have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-(1 / 2) : ℝ)]

/-- `(1 - p) ^ (-y) ≤ exp (y p (1 + 2 p))` for `p ≤ 1/2`. -/
theorem one_sub_rpow_neg_le {p y : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hy : 0 ≤ y) :
    (1 - p) ^ (-y) ≤ Real.exp (y * (p * (1 + 2 * p))) := by
  have hq : 0 < 1 - p := by linarith
  rw [Real.rpow_def_of_pos hq]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -Real.log (1 - p) ≤ p * (1 + 2 * p) := by
    have h2 : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv, ← one_div] at h2
    have h3 : 1 / (1 - p) ≤ 1 + p * (1 + 2 * p) := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_nonneg (mul_nonneg hp0 hp0) (by linarith : (0 : ℝ) ≤ 1 - 2 * p)]
    linarith
  nlinarith

/-- The power of `p` in the ratio, for a gadget with long paths: if `ℓ + 1 ≥ ln (1/p)`, then
`p ^ (-d/2) ≤ 2 / p` for `d = 2 + 1 / (ℓ + 1)`. -/
theorem rpow_neg_le_two_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ℓ : ℕ}
    (hℓ : Real.log (1 / p) ≤ (ℓ : ℝ) + 1) :
    p ^ (-((2 + 1 / ((ℓ : ℝ) + 1)) / 2)) ≤ 2 / p := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  rw [one_div, Real.log_inv] at hℓ
  have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
  rw [Real.rpow_def_of_pos hp0]
  have h1 : Real.log p * -((2 + 1 / ((ℓ : ℝ) + 1)) / 2) ≤ -Real.log p + 1 / 2 := by
    have h2 : -Real.log p / ((ℓ : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hℓ0]
      exact hℓ
    have e : Real.log p * -((2 + 1 / ((ℓ : ℝ) + 1)) / 2) =
        -Real.log p + -Real.log p / ((ℓ : ℝ) + 1) / 2 := by
      field_simp
      ring
    rw [e]
    linarith
  calc Real.exp (Real.log p * -((2 + 1 / ((ℓ : ℝ) + 1)) / 2))
      ≤ Real.exp (-Real.log p + 1 / 2) := Real.exp_le_exp.mpr h1
    _ = (1 / p) * Real.exp (1 / 2) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log hp0, inv_eq_one_div]
    _ ≤ (1 / p) * 2 := mul_le_mul_of_nonneg_left exp_half_le_two (by positivity)
    _ = 2 / p := by ring

/-- The power of `p` in the ratio, for `ℓ = 0`: `p ^ (-3/2) ≤ 1 / p²`. -/
theorem rpow_neg_le_inv_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p ^ (-((2 + 1 / (((0 : ℕ) : ℝ) + 1)) / 2)) ≤ 1 / p ^ 2 := by
  have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
  have e : (1 : ℝ) / p ^ 2 = Real.exp (Real.log p * (-2)) := by
    rw [← Real.rpow_def_of_pos hp0, Real.rpow_neg hp0.le, one_div]
    norm_num
  rw [e, Real.rpow_def_of_pos hp0]
  refine Real.exp_le_exp.mpr ?_
  norm_num
  nlinarith

/-- **A bound for the ratio.** For `p ≤ 1/2`, a bound `w` for the number of vertices and a bound
`a` for the power of `p`, the ratio is at most `w² a exp (w p (1 + 2 p) / 2) / n`. -/
theorem existenceRatio_le {n v : ℕ} {d p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {w a : ℝ}
    (hw : (v : ℝ) ≤ w) (ha : p ^ (-(d / 2)) ≤ a) :
    existenceRatio n v d p ≤ w ^ 2 * a * Real.exp (w * (p * (1 + 2 * p)) / 2) / n := by
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := hv0.trans hw
  have hq : 0 < 1 - p := by linarith
  have h1 : (v : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hv0 hw 2
  have h2 : (1 - p) ^ (-((v : ℝ) / 2)) ≤ Real.exp (w * (p * (1 + 2 * p)) / 2) := by
    refine (one_sub_rpow_neg_le hp0.le hp (by positivity)).trans (Real.exp_le_exp.mpr ?_)
    have h3 : 0 ≤ p * (1 + 2 * p) := by positivity
    nlinarith
  have ha0 : 0 ≤ p ^ (-(d / 2)) := Real.rpow_nonneg hp0.le _
  unfold existenceRatio
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul (mul_le_mul h1 ha ha0 (sq_nonneg w)) h2 (Real.rpow_nonneg hq.le _)
    (mul_nonneg (sq_nonneg w) (ha0.trans ha))

/-- The number of vertices of the gadget is at most `(ℓ + 1) t²`. -/
theorem gadget_card_le (t ℓ : ℕ) : t + (ℓ + 1) * (t * (t - 1)) ≤ (ℓ + 1) * t ^ 2 := by
  rcases t with _ | s
  · simp
  · rw [Nat.add_sub_cancel]
    nlinarith

/-! ### Probabilities -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A larger bound fails more often. -/
theorem prob_mono_ceil (p : unitInterval) {b b' : ℝ} (h : b ≤ b') :
    (SimpleGraph.binomialRandom V p).real {G | fcIndependentSet G 1 < (⌈b⌉₊ : ℕ∞)} ≤
      (SimpleGraph.binomialRandom V p).real {G | fcIndependentSet G 1 < (⌈b'⌉₊ : ℕ∞)} := by
  refine MeasureTheory.measureReal_mono (fun G hG => ?_)
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact lt_of_lt_of_le hG (by exact_mod_cast Nat.ceil_le_ceil h)

/-- A bound that is at most the number of vertices never fails. -/
theorem prob_eq_zero_of_le_card (p : unitInterval) {b : ℝ} (h : b ≤ Fintype.card V) :
    (SimpleGraph.binomialRandom V p).real {G | fcIndependentSet G 1 < (⌈b⌉₊ : ℕ∞)} = 0 := by
  have hempty : {G : SimpleGraph V | fcIndependentSet G 1 < (⌈b⌉₊ : ℕ∞)} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact le_trans (by exact_mod_cast Nat.ceil_le.mpr h) (Proof.card_le_fcIndependentSet G)
  rw [hempty, MeasureTheory.measureReal_empty]

/-- **The probability of failure is at most `2 g²`.** -/
theorem gadget_random_two (t ℓ : ℕ) (p : unitInterval) (hℓ : Even ℓ) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hn : 0 < Fintype.card V) :
    (SimpleGraph.binomialRandom V p).real
        {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ t - 2⌉₊ : ℕ∞)} ≤
      2 * existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
        (2 + 1 / ((ℓ : ℝ) + 1)) p ^ 2 := by
  have h := Proof.gadget_random (V := V) t ℓ p hℓ hp0 hp1 hn
  have hg0 := existenceRatio_nonneg (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
    (2 + 1 / ((ℓ : ℝ) + 1)) hp0.le hp1.le
  rcases le_or_gt (existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
    (2 + 1 / ((ℓ : ℝ) + 1)) p) 1 with hle | hgt
  · refine h.trans ?_
    have he : Real.exp (existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
        (2 + 1 / ((ℓ : ℝ) + 1)) p) ≤ 4 := by
      have h1 := Real.exp_le_exp.mpr hle
      have h2 := Real.exp_one_lt_d9
      linarith
    nlinarith [sq_nonneg (existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
      (2 + 1 / ((ℓ : ℝ) + 1)) p)]
  · calc (SimpleGraph.binomialRandom V p).real
          {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ t - 2⌉₊ : ℕ∞)} ≤ 1 :=
        MeasureTheory.measureReal_le_one
      _ ≤ 2 * existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
            (2 + 1 / ((ℓ : ℝ) + 1)) p ^ 2 := by nlinarith

end Lemmata.AverageCaseSTAB
