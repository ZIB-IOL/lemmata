module

public import Lemmata.ThreeSpaceColoring.LocalEstimate
public import Lemmata.ThreeSpaceColoring.WeakEdge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fourier analysis of the spherical autocorrelation of a bounded color class.
The unit-radius transform and Plancherel convention are those of Pelleriti's
ThreeSpaceColoring.SphericalConvolution and Plancherel. -/

@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring MeasureTheory Set Real FourierTransform
open scoped FourierTransform ENNReal
noncomputable section

/-- Spherical mean at radius `r`, using probability measure on the directions. -/
def meanAt (r : ℝ) (f : Space → ℂ) (x : Space) : ℂ :=
  ∫ u, f (x + r • u) ∂directionLaw

private theorem joint_integrable (r : ℝ) {f : Space → ℂ} (hm : Measurable f)
    (hf : Integrable f) :
    Integrable (fun p : Space × Space => f (p.1 + r • p.2)) (volume.prod directionLaw) := by
  apply (integrable_prod_iff' (hm.comp (measurable_fst.add (measurable_snd.const_smul r))).aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun u => translated_integrable hf (r • u)), ?_⟩
  change Integrable (fun y : Space => ∫ x, ‖f (x + r • y)‖) directionLaw
  simpa only [integral_add_right_eq_self (fun x => ‖f x‖)] using
    (integrable_const (μ := directionLaw) (∫ x, ‖f x‖))

private theorem transform_mean {r : ℝ} (hr : 0 ≤ r) {f : Space → ℂ} (hm : Measurable f)
    (hf : Integrable f) (ξ : Space) :
    𝓕 (meanAt r f) ξ = (sinc (r * (2 * π * ‖ξ‖)) : ℂ) * 𝓕 f ξ := by
  let F (x u : Space) := Real.fourierChar (-inner ℝ x ξ) • f (x + r • u)
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Space × Space => ((Real.fourierChar (-inner ℝ p.1 ξ) : ℂ) * f (p.1 + r • p.2)))
    exact (by fun_prop : Continuous (fun p : Space × Space => (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ))).measurable.mul
      (hm.comp (measurable_fst.add (measurable_snd.const_smul r)))
  have hF : Integrable (Function.uncurry F) (volume.prod directionLaw) :=
    (joint_integrable r hm hf).norm.mono' hFm.aestronglyMeasurable
      (.of_forall fun p => by simp [F, Function.uncurry, Circle.norm_smul])
  have hx (x : Space) : Real.fourierChar (-inner ℝ x ξ) • meanAt r f x =
      ∫ u, F x u ∂directionLaw := by simp [F, meanAt, Circle.smul_def, integral_const_mul]
  have hu (u : Space) : (∫ x, F x u) = (Real.fourierChar (inner ℝ (r • u) ξ) : ℂ) * 𝓕 f ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ Space) f (r • u)) ξ
  rw [Real.fourier_eq]
  simp_rw [hx]
  rw [integral_integral_swap hF]
  simp_rw [hu, real_inner_smul_left, ← real_inner_smul_right]
  rw [integral_mul_const, integral_direction_phase, norm_smul, Real.norm_of_nonneg hr]
  ring_nf

/-- Plancherel in integral form for two possibly different complex functions. -/
private theorem cross_plancherel {f g : Space → ℂ} (f₁ : Integrable f) (g₁ : Integrable g)
    (f₂ : MemLp f 2) (g₂ : MemLp g 2) :
    (∫ x, inner ℂ (f x) (g x)) = ∫ ξ, inner ℂ (𝓕 f ξ) (𝓕 g ξ) := by
  calc
    _ = inner ℂ (f₂.toLp f) (g₂.toLp g) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [f₂.coeFn_toLp, g₂.coeFn_toLp] with x hx hy
      rw [hx, hy]
    _ = inner ℂ (𝓕 (f₂.toLp f)) (𝓕 (g₂.toLp g)) := (Lp.inner_fourier_eq _ _).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourier_ae_eq_L2 f₁ f₂, fourier_ae_eq_L2 g₁ g₂] with x hx hy
      rw [hx, hy]

/-- Total pair incidence, integrated over the first endpoint in `A`. -/
def hits (A : Set Space) (r : ℝ) : ℝ :=
  ∫ x in A, ∫ u, A.indicator (fun _ => (1 : ℝ)) (x + r • u) ∂directionLaw

def indicatorC (A : Set Space) : Space → ℂ := A.indicator (fun _ => 1)

def powerSpectrum (A : Set Space) (ξ : Space) : ℝ := ‖𝓕 (indicatorC A) ξ‖ ^ 2

private theorem indicatorL1 {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤) :
    Integrable (indicatorC A) :=
  memLp_one_iff_integrable.mp (memLp_indicator_const 1 hA.nullMeasurableSet 1 (.inr hv))
private theorem indicatorL2 {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤) :
    MemLp (indicatorC A) 2 := memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr hv)

theorem integrable_power {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤) :
    Integrable (powerSpectrum A) := integrable_sq_norm_fourier (indicatorL1 hA hv) (indicatorL2 hA hv)

theorem total_power {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤) :
    (∫ ξ, powerSpectrum A ξ) = volume.real A := by
  unfold powerSpectrum
  rw [integral_sq_norm_fourier (indicatorL1 hA hv) (indicatorL2 hA hv)]
  have he (x : Space) : ‖indicatorC A x‖ ^ 2 = A.indicator (fun _ => (1 : ℝ)) x := by
    classical
    by_cases h : x ∈ A <;> simp [indicatorC, h]
  simp_rw [he]
  rw [integral_indicator hA, setIntegral_const]; simp

private theorem mean_indicator_cast (A : Set Space) (r : ℝ) (x : Space) :
    meanAt r (indicatorC A) x = ((∫ u, A.indicator (fun _ => (1 : ℝ)) (x+r • u) ∂directionLaw) : ℝ) := by
  rw [meanAt, ← integral_complex_ofReal]
  apply integral_congr_ae
  classical
  exact .of_forall fun u => by
    by_cases h : x+r • u ∈ A <;> simp [indicatorC, h]

private theorem mean_indicator_bound (A : Set Space) (r : ℝ) (x : Space) : ‖meanAt r (indicatorC A) x‖ ≤ 1 := by
  have H (u : Space) : ‖indicatorC A (x + r • u)‖ ≤ 1 := by
    classical
    by_cases h : x + r • u ∈ A <;> simp [indicatorC, h]
  simpa [meanAt] using norm_integral_le_of_norm_le_const (μ := directionLaw) (.of_forall H)

/-- The radial autocorrelation is the sinc transform of the power spectrum. -/
theorem hits_spectral {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤)
    {r : ℝ} (hr : 0 ≤ r) :
    hits A r = ∫ ξ, sinc (r * (2 * π * ‖ξ‖)) * powerSpectrum A ξ := by
  let f := indicatorC A
  let g := meanAt r f
  have hm : Measurable f := measurable_const.indicator hA
  have hf₁ := indicatorL1 hA hv
  have hf₂ := indicatorL2 hA hv
  have hg₁ : Integrable g := (joint_integrable r hm hf₁).integral_prod_left
  have hg₂ : MemLp g 2 := by
    apply (memLp_two_iff_integrable_sq_norm hg₁.aestronglyMeasurable).mpr
    apply hg₁.norm.mono' (hg₁.aestronglyMeasurable.norm.pow _) (.of_forall fun x => ?_)
    change ‖‖g x‖ ^ 2‖ ≤ ‖g x‖
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (norm_nonneg (g x)) (sub_nonneg.mpr (mean_indicator_bound A r x))]
  apply Complex.ofReal_injective
  rw [hits, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_indicator hA]
  calc
    _ = ∫ x, inner ℂ (f x) (g x) := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        classical
        by_cases hx : x ∈ A
        · simpa [f, g, indicatorC, hx, RCLike.inner_apply] using (mean_indicator_cast A r x).symm
        · simp [f, indicatorC, hx, RCLike.inner_apply]
    _ = _ := (cross_plancherel hf₁ hg₁ hf₂ hg₂).trans (by
      apply integral_congr_ae
      exact .of_forall fun ξ => by
        change inner ℂ (𝓕 f ξ) (𝓕 (meanAt r f) ξ) = _
        rw [transform_mean hr hm hf₁]
        rw [show (↑(sinc (r*(2*π*‖ξ‖))) : ℂ) * 𝓕 f ξ = (↑(sinc (r*(2*π*‖ξ‖))) : ℂ) • 𝓕 f ξ from rfl, inner_smul_right]
        simp [powerSpectrum, f, inner_self_eq_norm_sq_to_K])

theorem hits_one_zero {A : Set Space} (ind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) : hits A 1 = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  apply integral_eq_zero_of_ae
  filter_upwards [ae_directionLaw_norm] with u hu
  have hn : x + (1:ℝ) • u ∉ A := by
    intro h
    apply ind x hx _ h
    simpa [dist_eq_norm] using hu
  exact Set.indicator_of_notMem hn _

/-- The elementary uniform bound for the sine difference quotient. -/
theorem sinc_diff_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |r * sinc (r*t) - sinc t| ≤ |r-1| := by
  by_cases h : t = 0
  · simp [h]
  rw [sinc_of_ne_zero (mul_ne_zero hr.ne' h), sinc_of_ne_zero h]
  have he : r * (sin (r*t)/(r*t)) - sin t/t = (sin (r*t)-sin t)/t := by field_simp
  rw [he, abs_div, div_le_iff₀ (abs_pos.mpr h), ← abs_mul, sub_mul, one_mul]
  exact abs_sin_sub_sin_le _ _

private theorem integrable_kernel {A : Set Space} (hm : MeasurableSet A) (hv : volume A ≠ ⊤) (r : ℝ) :
    Integrable (fun ξ => sinc (r * (2 * π * ‖ξ‖)) * powerSpectrum A ξ) := by
  apply (integrable_power hm hv).mono' ((Real.continuous_sinc.comp (by fun_prop)).measurable.aestronglyMeasurable.mul
    (integrable_power hm hv).aestronglyMeasurable)
  filter_upwards [] with ξ
  change ‖sinc (r*(2*π*‖ξ‖)) * powerSpectrum A ξ‖ ≤ powerSpectrum A ξ
  have hp : 0 ≤ powerSpectrum A ξ := sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_sinc_le_one _) hp

/-- Probability cost before normalization by the volume of the sampling window. -/
theorem hits_le {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤)
    (ind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {r : ℝ} (hr : 0 < r) :
    hits A r ≤ (|r-1| / r) * volume.real A := by
  have h0 := hits_one_zero ind
  rw [hits_spectral hA hv (by norm_num : (0:ℝ) ≤ 1)] at h0
  rw [hits_spectral hA hv hr.le]
  have hdiff : r * (∫ ξ, sinc (r*(2*π*‖ξ‖)) * powerSpectrum A ξ) - 0 ≤ |r-1| * volume.real A := by
    rw [← h0, ← integral_const_mul, ← integral_sub ((integrable_kernel hA hv r).const_mul _) (integrable_kernel hA hv 1),
      ← total_power hA hv, ← integral_const_mul]
    apply integral_mono (((integrable_kernel hA hv r).const_mul _).sub (integrable_kernel hA hv 1)) ((integrable_power hA hv).const_mul _)
    intro ξ
    simp only [one_mul, Pi.sub_apply]
    calc
      _ = (r*sinc (r*(2*π*‖ξ‖)) - sinc (2*π*‖ξ‖)) * powerSpectrum A ξ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (sinc_diff_le hr _)) (sq_nonneg _)
  have hb := (le_div_iff₀' hr).mpr (by simpa using hdiff)
  calc
    _ ≤ (|r-1| * volume.real A)/r := hb
    _ = _ := by ring

end
end Lemmata.ThreeSpaceColorBounds
