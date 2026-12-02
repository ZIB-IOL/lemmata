module

public import Lemmata.AverageCaseSTAB.Proof.Estimates
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Sparse random graphs: gadgets with long paths

For `p ≤ 1/4` the gadget is chosen with `ℓ = 2 ⌈ln (1/p) / 2⌉`, so that the power of `p` in
the ratio is at most `2 / p`, and with `t = ⌈x⌉ + 3` for a target exponent `x ≥ 1`. The gadget
has at most `w = 100 ln (1/p) x²` vertices, and the probability that the formulation complexity
is below `(3/2) ^ x` is at most `2 (w² (2/p) e ^ (p w) / n)²`. The two ranges of small `p` of
Main Theorem 4.4 are the cases `x = 1 / √(p ln (1/p))` and `x = δ √(√(p n) / ln (1/p))`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `ln (1/p) ≥ 1` for `p ≤ 1/4`. -/
theorem one_le_log_inv {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) : 1 ≤ Real.log (1 / p) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 : (4 : ℝ) ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  linarith

/-- **Gadgets with long paths.** For `p ≤ 1/4` and `x ≥ 1`, the formulation complexity of the
stable set problem of the random graph is below `(3/2) ^ x` with probability at most
`2 (w² (2/p) e ^ (p w) / n)²`, where `w = 100 ln (1/p) x²`. -/
theorem prob_long_paths (p : unitInterval) (hn : 0 < Fintype.card V) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) ≤ 1 / 4) {x : ℝ} (hx : 1 ≤ x) :
    (SimpleGraph.binomialRandom V p).real
        {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ x⌉₊ : ℕ∞)} ≤
      2 * ((100 * Real.log (1 / (p : ℝ)) * x ^ 2) ^ 2 * (2 / (p : ℝ)) *
        Real.exp ((p : ℝ) * (100 * Real.log (1 / (p : ℝ)) * x ^ 2)) / Fintype.card V) ^ 2 := by
  have hp1 : (p : ℝ) < 1 := by linarith
  have hL1 := one_le_log_inv hp0 hp
  have hx0 : 0 ≤ x := by linarith
  -- the size of the gadget
  have ht1 : ((⌈x⌉₊ + 3 : ℕ) : ℝ) ≤ 5 * x := by
    have := ceil_add_three_le hx0
    linarith
  -- the length of the paths
  have hℓe : Even (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊) := even_two_mul _
  have hℓ1 : Real.log (1 / (p : ℝ)) ≤ ((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) := by
    have := Nat.le_ceil (Real.log (1 / (p : ℝ)) / 2)
    push_cast
    linarith
  have hℓ2 : ((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) ≤ Real.log (1 / (p : ℝ)) + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log (1 / (p : ℝ)) / 2 by linarith)
    push_cast
    linarith
  -- the number of vertices
  have hw : (((⌈x⌉₊ + 3) + (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) *
      ((⌈x⌉₊ + 3) * ((⌈x⌉₊ + 3) - 1)) : ℕ) : ℝ) ≤ 100 * Real.log (1 / (p : ℝ)) * x ^ 2 := by
    have h1 : (((⌈x⌉₊ + 3) + (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) *
        ((⌈x⌉₊ + 3) * ((⌈x⌉₊ + 3) - 1)) : ℕ) : ℝ) ≤
        (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) * (⌈x⌉₊ + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast gadget_card_le (⌈x⌉₊ + 3) (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊)
    refine h1.trans ?_
    have h2 : (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) * (⌈x⌉₊ + 3) ^ 2 : ℕ) : ℝ) =
        (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) + 1) * ((⌈x⌉₊ + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast
      ring
    rw [h2]
    have h3 : ((⌈x⌉₊ + 3 : ℕ) : ℝ) ^ 2 ≤ (5 * x) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) ht1 2
    calc (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) + 1) * ((⌈x⌉₊ + 3 : ℕ) : ℝ) ^ 2
        ≤ (4 * Real.log (1 / (p : ℝ))) * (5 * x) ^ 2 :=
          mul_le_mul (by linarith) h3 (sq_nonneg _) (by linarith)
      _ = 100 * Real.log (1 / (p : ℝ)) * x ^ 2 := by ring
  have hw0 : 0 ≤ 100 * Real.log (1 / (p : ℝ)) * x ^ 2 := by positivity
  -- the ratio
  have hℓ3 : Real.log (1 / (p : ℝ)) ≤
      ((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) + 1 := by linarith
  have hg := existenceRatio_le (n := Fintype.card V) hp0 (by linarith) hw
    (rpow_neg_le_two_div (ℓ := 2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊) hp0 hp1.le hℓ3)
  have hexp : Real.exp (100 * Real.log (1 / (p : ℝ)) * x ^ 2 * ((p : ℝ) * (1 + 2 * (p : ℝ))) / 2) ≤
      Real.exp ((p : ℝ) * (100 * Real.log (1 / (p : ℝ)) * x ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg hw0 hp0.le]
  have hg' : existenceRatio (Fintype.card V)
      ((⌈x⌉₊ + 3) + (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) *
        ((⌈x⌉₊ + 3) * ((⌈x⌉₊ + 3) - 1)))
      (2 + 1 / (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) + 1)) p ≤
      (100 * Real.log (1 / (p : ℝ)) * x ^ 2) ^ 2 * (2 / (p : ℝ)) *
        Real.exp ((p : ℝ) * (100 * Real.log (1 / (p : ℝ)) * x ^ 2)) / Fintype.card V := by
    refine hg.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hg0 := existenceRatio_nonneg (Fintype.card V)
    ((⌈x⌉₊ + 3) + (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) *
      ((⌈x⌉₊ + 3) * ((⌈x⌉₊ + 3) - 1)))
    (2 + 1 / (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) + 1)) hp0.le hp1.le
  calc (SimpleGraph.binomialRandom V p).real
        {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ x⌉₊ : ℕ∞)}
      ≤ (SimpleGraph.binomialRandom V p).real
          {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (⌈x⌉₊ + 3) - 2⌉₊ : ℕ∞)} :=
        prob_mono_ceil p (rpow_le_pow_ceil_sub hx0)
    _ ≤ 2 * existenceRatio (Fintype.card V)
          ((⌈x⌉₊ + 3) + (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ + 1) *
            ((⌈x⌉₊ + 3) * ((⌈x⌉₊ + 3) - 1)))
          (2 + 1 / (((2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊ : ℕ) : ℝ) + 1)) p ^ 2 :=
        gadget_random_two (⌈x⌉₊ + 3) (2 * ⌈Real.log (1 / (p : ℝ)) / 2⌉₊) p hℓe hp0 hp1 hn
    _ ≤ 2 * ((100 * Real.log (1 / (p : ℝ)) * x ^ 2) ^ 2 * (2 / (p : ℝ)) *
          Real.exp ((p : ℝ) * (100 * Real.log (1 / (p : ℝ)) * x ^ 2)) / Fintype.card V) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hg' 2) (by norm_num)

end Lemmata.AverageCaseSTAB
