module

public import Lemmata.ThreeSpaceColoring.SphericalConvolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The uniform height law on the two-dimensional sphere -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Real Complex
open scoped ENNReal

/-- Uniform probability on the interval of possible heights of a unit vector. -/
@[expose] noncomputable def heightLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1) 1)

instance : IsProbabilityMeasure heightLaw := ⟨by norm_num [heightLaw, Real.volume_Ioc]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem charFun_heightLaw (t : ℝ) : charFun heightLaw t = Real.sinc t := by
  rw [charFun_apply_real, heightLaw, integral_smul_measure]
  have he : (∫ x in Ioc (-1:ℝ) 1, Complex.exp (t * x * Complex.I)) =
      ∫ x in (-1:ℝ)..1, Complex.exp (((x*t : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simp [mul_comm]
  rw [he]
  by_cases ht : t = 0
  · subst t
    norm_num
  · rw [intervalIntegral.integral_comp_mul_right (f := fun z : ℝ => Complex.exp (z*Complex.I)) ht]
    simp only [neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc]
    simp [Complex.real_smul, mul_assoc]
    field_simp [show (t : ℂ) ≠ 0 by exact_mod_cast ht]

/-- Every orthogonal projection of normalized surface measure onto a unit axis
is uniform between minus one and one. -/
theorem map_inner_directionLaw {v : Space} (hv : ‖v‖ = 1) :
    directionLaw.map (fun x => inner ℝ v x) = heightLaw := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_heightLaw, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have he (x : Space) : Complex.exp (t * (inner ℝ v x) * Complex.I) =
      Complex.exp (Complex.I * (inner ℝ (t • v) x : ℂ)) := by
    rw [real_inner_smul_left]; push_cast; ring_nf
  simp_rw [he, integral_sphere_exp, norm_smul, hv, mul_one, Real.norm_eq_abs]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht), Real.sinc_neg]

end Lemmata.ThreeSpaceColoring
