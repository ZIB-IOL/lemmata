module

public import Lemmata.ThreeSpaceColoring.SphericalFourier
public import Mathlib.Analysis.Fourier.FourierTransform

/-! # Fourier transform of a spherical average -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory FourierTransform Real
open scoped FourierTransform

/-- The unit-sphere averaging operator applied to a complex-valued function. -/
@[expose] noncomputable def sphericalMean (f : Space → ℂ) (x : Space) : ℂ :=
  ∫ u, f (x + u) ∂directionLaw

/-- Antipodal symmetry cancels the sine part of the Fourier integral. -/
theorem integral_sphere_sine_eq_zero (x : Space) :
    (∫ ω, Real.sin (inner ℝ x ω) ∂directionLaw) = 0 := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.sin (inner ℝ x ω))
  have He (ω : Space) : e ω = -ω := rfl
  simp only [He, inner_neg_right, Real.sin_neg, integral_neg] at H
  linarith

theorem integral_sphere_exp (x : Space) :
    (∫ u : Space, Complex.exp (Complex.I * (inner ℝ x u : ℂ)) ∂directionLaw) =
      (Real.sinc ‖x‖ : ℂ) := by
  have hi : Integrable (fun u : Space => Complex.exp (Complex.I * (inner ℝ x u : ℂ))) directionLaw := by
    apply Integrable.of_bound (by fun_prop) 1
    exact .of_forall fun u => by simp [Complex.norm_exp]
  apply Complex.ext
  · change RCLike.re (∫ u : Space, Complex.exp (Complex.I * (inner ℝ x u : ℂ)) ∂directionLaw) = Real.sinc ‖x‖
    rw [← integral_re hi, ← sphereCosineKernel_eq_sinc]
    change (∫ u : Space, (Complex.exp (Complex.I * (inner ℝ x u : ℂ))).re ∂directionLaw) = _
    simp [sphereCosineKernel, Complex.exp_re]
  · change RCLike.im (∫ u : Space, Complex.exp (Complex.I * (inner ℝ x u : ℂ)) ∂directionLaw) = 0
    rw [← integral_im hi]
    change (∫ u : Space, (Complex.exp (Complex.I * (inner ℝ x u : ℂ))).im ∂directionLaw) = _
    simpa [Complex.exp_im] using integral_sphere_sine_eq_zero x

theorem integral_direction_phase (ξ : Space) :
    (∫ u : Space, (Real.fourierChar (inner ℝ u ξ) : ℂ) ∂directionLaw) =
      Real.sinc (2*π*‖ξ‖) := by
  convert integral_sphere_exp ((2*π) • ξ) using 1
  · congr 1
    funext u
    rw [Real.fourierChar_apply, real_inner_smul_left, real_inner_comm ξ u]
    push_cast
    ring_nf
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]

theorem translated_integrable {f : Space → ℂ} (hf : Integrable f) (u : Space) :
    Integrable (fun x => f (x+u)) :=
  (measurePreserving_add_right volume u).integrable_comp_of_integrable hf

private theorem integrable_joint_translation {f : Space → ℂ} (hm : Measurable f) (hf : Integrable f) :
    Integrable (fun p : Space × Space => f (p.1+p.2)) (volume.prod directionLaw) := by
  apply (integrable_prod_iff' (hm.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable).mpr
  refine ⟨.of_forall (translated_integrable hf), ?_⟩
  change Integrable (fun y : Space => ∫ x, ‖f (x+y)‖) directionLaw
  simpa only [integral_add_right_eq_self (fun x => ‖f x‖)] using
    (integrable_const (μ := directionLaw) (∫ x, ‖f x‖))

theorem integrable_sphericalMean {f : Space → ℂ} (hm : Measurable f) (hf : Integrable f) :
    Integrable (sphericalMean f) := (integrable_joint_translation hm hf).integral_prod_left

/-- The multiplier for averaging unit translations with Mathlib's Fourier convention. -/
theorem fourier_sphericalMean {f : Space → ℂ} (hm : Measurable f) (hf : Integrable f) (ξ : Space) :
    𝓕 (sphericalMean f) ξ = (Real.sinc (2*π*‖ξ‖) : ℂ) * 𝓕 f ξ := by
  let F (x u : Space) := Real.fourierChar (-inner ℝ x ξ) • f (x+u)
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Space × Space => ((Real.fourierChar (-inner ℝ p.1 ξ) : ℂ) * f (p.1+p.2)))
    exact (by fun_prop : Continuous (fun p : Space × Space => (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ))).measurable.mul (hm.comp (measurable_fst.add measurable_snd))
  have hF : Integrable (Function.uncurry F) (volume.prod directionLaw) :=
    (integrable_joint_translation hm hf).norm.mono' hFm.aestronglyMeasurable
      (.of_forall fun p => by simp [F, Function.uncurry, Circle.norm_smul])
  have hx (x : Space) : Real.fourierChar (-inner ℝ x ξ) • sphericalMean f x =
      ∫ u, F x u ∂directionLaw := by simp [F, sphericalMean, Circle.smul_def, integral_const_mul]
  have hu (u : Space) : (∫ x, F x u) = (Real.fourierChar (inner ℝ u ξ) : ℂ) * 𝓕 f ξ := by
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ Space) f u) ξ
  rw [Real.fourier_eq]
  simp_rw [hx]
  rw [integral_integral_swap hF]
  simp_rw [hu]
  rw [integral_mul_const, integral_direction_phase]

end Lemmata.ThreeSpaceColoring
