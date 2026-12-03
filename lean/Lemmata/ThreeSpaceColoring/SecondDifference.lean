module

public import Lemmata.ThreeSpaceColoring.FrequencyEstimate
public import Lemmata.ThreeSpaceColoring.SphericalConvolution

/-! # The uniform little-o estimate for centered differences of spherical means -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory FourierTransform Real Filter
open scoped Topology

/-- Centered second difference at displacement $h$. -/
@[expose] def secondDifference (g : Space → ℂ) (h x : Space) :=
  (g (x+h) - g x) + (g (x+(-h)) - g x)

theorem secondDifference_integrable {g : Space → ℂ} (hg : Integrable g) (h : Space) :
    Integrable (secondDifference g h) :=
  ((translated_integrable hg h).sub hg).add ((translated_integrable hg (-h)).sub hg)

theorem secondDifference_memLp {g : Space → ℂ} (hg : MemLp g 2) (h : Space) :
    MemLp (secondDifference g h) 2 :=
  ((hg.comp_measurePreserving (measurePreserving_add_right volume h)).sub hg).add
    ((hg.comp_measurePreserving (measurePreserving_add_right volume (-h))).sub hg)

private theorem add_phase (t : ℝ) :
    (fourierChar t : ℂ) + (fourierChar (-t) : ℂ) = (2 * cos (2*π*t) : ℝ) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re]
    simp [fourierChar_apply, Complex.exp_re, two_mul]
  · rw [Complex.add_im, Complex.ofReal_im]
    simp [fourierChar_apply, Complex.exp_im]

theorem fourier_secondDifference {g : Space → ℂ} (hg : Integrable g) (h ξ : Space) :
    𝓕 (secondDifference g h) ξ = ((2*(cos (2*π*inner ℝ h ξ) - 1) : ℝ) : ℂ) * 𝓕 g ξ := by
  let k (x : Space) := fourierChar (-inner ℝ x ξ)
  have hi {q : Space → ℂ} (hq : Integrable q) : Integrable (fun x => k x • q x) :=
    (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ Space) continuous_fourierChar
      (innerSL ℝ).continuous₂ ξ).2 hq
  have he (v : Space) : (∫ x, k x • g (x+v)) = (fourierChar (inner ℝ v ξ) : ℂ) * 𝓕 g ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume (innerₗ Space) g v) ξ
  change (∫ x, k x • ((g (x+h)-g x) + (g (x+(-h))-g x))) = _
  simp_rw [smul_add, smul_sub]
  have hadd := integral_add ((hi (translated_integrable hg h)).sub (hi hg))
    ((hi (translated_integrable hg (-h))).sub (hi hg))
  simp only [Pi.sub_apply] at hadd
  rw [hadd,
    integral_sub (hi (translated_integrable hg h)) (hi hg),
    integral_sub (hi (translated_integrable hg (-h))) (hi hg), he, he, inner_neg_left]
  change ((fourierChar (inner ℝ h ξ) : ℂ) * 𝓕 g ξ - 𝓕 g ξ) +
    ((fourierChar (-(inner ℝ h ξ)) : ℂ) * 𝓕 g ξ - 𝓕 g ξ) = _
  have phase := add_phase (inner ℝ h ξ)
  push_cast at phase ⊢
  linear_combination (𝓕 g ξ) * phase

private theorem frequency_energy_integrable {f : Space → ℂ} (h1 : Integrable f) (h2 : MemLp f 2)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ξ => frequencyBound r ξ ^ 2 * ‖𝓕 f ξ‖^2) := by
  have hF := integrable_sq_norm_fourier h1 h2
  have hc : Continuous (frequencyBound r) := by unfold frequencyBound; fun_prop
  apply (hF.const_mul 16).mono' ((hc.pow 2).aestronglyMeasurable.mul hF.aestronglyMeasurable)
  apply Eventually.of_forall
  intro ξ
  change ‖frequencyBound r ξ ^ 2 * ‖𝓕 f ξ‖^2‖ ≤ 16 * ‖𝓕 f ξ‖^2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hb : frequencyBound r ξ ≤ 4 := min_le_left _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (frequencyBound_nonneg hr ξ))]

/-- Every displacement in the radius-$2r$ ball obeys the same spectral bound. -/
theorem secondDifference_energy_le {f : Space → ℂ} (hm : Measurable f) (h1 : Integrable f)
    (h2 : MemLp f 2) (hg : MemLp (sphericalMean f) 2)
    {r : ℝ} (hr : 0 < r) {h : Space} (hh : ‖h‖ ≤ 2*r) :
    (∫ x, ‖secondDifference (sphericalMean f) h x‖^2) ≤
      r^2 * ∫ ξ, frequencyBound r ξ ^ 2 * ‖𝓕 f ξ‖^2 := by
  have hD1 := secondDifference_integrable (integrable_sphericalMean hm h1) h
  have hD2 := secondDifference_memLp hg h
  rw [← integral_sq_norm_fourier hD1 hD2, ← integral_const_mul]
  apply integral_mono (integrable_sq_norm_fourier hD1 hD2)
    ((frequency_energy_integrable h1 h2 hr.le).const_mul _)
  intro ξ
  change ‖𝓕 (secondDifference (sphericalMean f) h) ξ‖^2 ≤ r^2*(frequencyBound r ξ ^ 2 * ‖𝓕 f ξ‖^2)
  rw [fourier_secondDifference (integrable_sphericalMean hm h1), fourier_sphericalMean hm h1,
    ← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((r * frequencyBound r ξ) * ‖𝓕 f ξ‖)^2 := by
      gcongr; exact cos_sinc_bound hr hh ξ
    _ = _ := by ring

end Lemmata.ThreeSpaceColoring
