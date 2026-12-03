module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Niven
public import Mathlib.Tactic

public section

namespace Lemmata.ThreeSpaceColoring

/-- On the circle of unit neighbors of a point on the unit sphere, a unit chord
subtends this angle at the center of the circle. -/
noncomputable def neighborAngle : ℝ := 2 * Real.arcsin (1 / Real.sqrt 3)

theorem cos_neighborAngle : Real.cos neighborAngle = 1 / 3 := by
  have hs : 1 ≤ Real.sqrt 3 := by norm_num
  have ht : 1 / Real.sqrt 3 ≤ 1 := (div_le_one (by positivity)).mpr hs
  have hl : -1 ≤ 1 / Real.sqrt 3 := le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
  rw [neighborAngle, Real.cos_two_mul_eq_one_sub, Real.sin_arcsin hl ht, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Malen's irrational-angle hypothesis holds at radius one. -/
theorem irrational_neighborAngle_div_pi : Irrational (neighborAngle / Real.pi) := by
  rintro ⟨q, hq⟩
  have hθ : neighborAngle = q * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hq.symm
  have hv := niven ⟨q, hθ⟩ ⟨(1 / 3 : ℚ), by rw [cos_neighborAngle]; norm_num⟩
  norm_num [cos_neighborAngle] at hv

end Lemmata.ThreeSpaceColoring
