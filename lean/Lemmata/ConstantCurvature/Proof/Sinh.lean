module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# Three identities for the hyperbolic sine

The quotients `d / sinh d` and `sinh d / d` occur in the logarithm and in the exponential map of
hyperbolic space. With the convention `0 / 0 = 0` of Lean the identities below hold for every
real number, including zero.
-/

namespace Lemmata.ConstantCurvature

theorem div_sinh_mul_sinh (d : ℝ) : d / Real.sinh d * Real.sinh d = d := by
  by_cases h : d = 0
  · simp [h]
  · exact div_mul_cancel₀ d (Real.sinh_ne_zero.mpr h)

theorem sinh_div_mul_self (d : ℝ) : Real.sinh d / d * d = Real.sinh d := by
  by_cases h : d = 0
  · simp [h]
  · exact div_mul_cancel₀ _ h

theorem abs_div_sinh_abs_mul_sinh (d : ℝ) : |d| / Real.sinh |d| * Real.sinh d = d := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h, div_sinh_mul_sinh]
  · rw [abs_of_nonpos h, Real.sinh_neg, neg_div_neg_eq, div_sinh_mul_sinh]

end Lemmata.ConstantCurvature
