module

public import Lemmata.AverageCaseSTAB.Proof.Dense
public import Lemmata.AverageCaseSTAB.Proof.Sparse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Special values of `p`

Tools for Corollary 4.5: thresholds for powers and logarithms of natural numbers, and identities
for powers of `n` in the case `p = n ^ (-ε)`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Filter Lemmata.ExtendedFormulations

/-- Powers of natural numbers with a positive exponent are eventually large. -/
theorem exists_nat_ge_rpow {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → M ≤ (n : ℝ) ^ a :=
  eventually_atTop.mp
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M)

/-- Logarithms of natural numbers are eventually large. -/
theorem exists_nat_ge_log (M : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → M ≤ Real.log n :=
  eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M)

/-- Powers of logarithms of natural numbers with a positive exponent are eventually large. -/
theorem exists_nat_ge_log_rpow {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → M ≤ Real.log n ^ a :=
  eventually_atTop.mp
    (((tendsto_rpow_atTop ha).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M)

/-- `n (n ^ (-ε)) ^ k = n ^ (1 - k ε)`. -/
theorem mul_rpow_neg_pow {n : ℝ} (hn : 0 < n) (ε : ℝ) (k : ℕ) :
    n * (n ^ (-ε)) ^ k = n ^ (1 - k * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, show (1 - k * ε : ℝ) = 1 + -ε * k by ring,
    Real.rpow_add hn, Real.rpow_one]

/-- `ln (1 / n ^ (-ε)) = ε ln n`. -/
theorem log_inv_rpow_neg {n : ℝ} (hn : 0 < n) (ε : ℝ) :
    Real.log (1 / n ^ (-ε)) = ε * Real.log n := by
  rw [one_div, Real.log_inv, Real.log_rpow hn]
  ring

/-- `√(n ^ a) = n ^ (a / 2)`. -/
theorem sqrt_rpow {n : ℝ} (hn : 0 ≤ n) (a : ℝ) : Real.sqrt (n ^ a) = n ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
  congr 1
  ring

end Lemmata.AverageCaseSTAB
