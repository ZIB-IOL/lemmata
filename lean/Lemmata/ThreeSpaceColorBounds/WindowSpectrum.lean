module

public import Lemmata.ThreeSpaceColorBounds.Stationarity
public import Lemmata.ThreeSpaceColorBounds.Placements

/-! # Fourier energy of expanding balls and of a nine-color partition -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring MeasureTheory MeasureTheory.Measure FourierTransform Metric Set Real Filter
open scoped FourierTransform ENNReal Topology
noncomputable section

def window (R : ℝ) : Set Space := ball 0 R

def centeredKernel (r : ℝ) (ξ : Space) : ℝ :=
  r*sinc (r*frequency ξ)-sinc (frequency ξ)-(r-1)/4*cos (frequency ξ)

theorem kernel_continuous (r : ℝ) : Continuous (centeredKernel r) := by
  unfold centeredKernel frequency; fun_prop

theorem kernel_bound {r : ℝ} (hr : 0 < r) (ξ : Space) :
    |centeredKernel r ξ| ≤ 3/4*|r-1| := centered_sinc_bound hr _

theorem kernel_at_zero (r : ℝ) : centeredKernel r 0 = (3/4)*(r-1) := by
  simp [centeredKernel,frequency]; ring

/-- Dilation of the ball multiplies the Fourier transform by the volume factor
and divides the characteristic frequency scale by the same radius. -/
theorem fourier_window_scale {R : ℝ} (hR : 0 < R) (ξ : Space) :
    𝓕 (indicatorC (window R)) ξ = (R^3) • 𝓕 (indicatorC (window 1)) (R • ξ) := by
  let f (z : Space) := Real.fourierChar (-inner ℝ z ξ) • indicatorC (window R) z
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure Space) f R (hR := hR.le)
  have he (z : Space) : f (R • z) =
      Real.fourierChar (-inner ℝ z (R • ξ)) • indicatorC (window 1) z := by
    have hm : R • z ∈ window R ↔ z ∈ window 1 := by
      simp only [window, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ (a := R) (b := ‖z‖) (c := 1) hR)
    by_cases hz : z ∈ window 1
    · simp [f, indicatorC, hz, hm.mpr hz, real_inner_smul_left, real_inner_smul_right]
    · simp [f, indicatorC, hz, mt hm.mp hz]
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at H
  simp_rw [he] at H
  rw [Real.fourier_eq, Real.fourier_eq]
  change (∫ z, f z) = _
  rw [H, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_smul]

theorem scaled_power_integral {R : ℝ} (hR : 0 < R) (g : Space → ℝ) :
    (∫ ξ, g ξ * powerSpectrum (window R) ξ) =
      R^3 * ∫ z, g (R⁻¹ • z)*powerSpectrum (window 1) z := by
  have he (ξ : Space) : g ξ * powerSpectrum (window R) ξ =
      (R^3)^2 * ((fun z => g (R⁻¹ • z)*powerSpectrum (window 1) z) (R • ξ)) := by
    simp only [powerSpectrum,fourier_window_scale hR,norm_smul,Real.norm_of_nonneg (pow_nonneg hR.le 3),
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun z => g (R⁻¹ • z)*powerSpectrum (window 1) z) R (hR := hR.le),
    show Module.finrank ℝ Space = 3 by simp [Space], smul_eq_mul]
  field_simp

/-- The normalized Fourier energy of expanding balls converges to evaluation
at zero, for every continuous bounded test function. -/
theorem window_concentrates {g : Space → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B)
    {R : ℕ → ℝ} (hr : ∀ n, 0 < R n) (hlim : Tendsto R atTop atTop) :
    Tendsto (fun n => (∫ ξ, g ξ * powerSpectrum (window (R n)) ξ)/(R n)^3) atTop
      (𝓝 (g 0 * volume.real (window 1))) := by
  let P := powerSpectrum (window 1)
  have hp : Integrable P := integrable_power measurableSet_ball measure_ball_lt_top.ne
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Space))
    (l := (atTop : Filter ℕ)) (F := fun n ξ => g ((R n)⁻¹ • ξ)*P ξ)
    (f := fun ξ => g 0*P ξ) (bound := fun ξ => B*‖P ξ‖)
    (.of_forall fun n => (show Continuous (fun ξ : Space => g ((R n)⁻¹ • ξ)) by fun_prop (disch := assumption)).aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun ξ => by
      rw [norm_mul, Real.norm_eq_abs (g _)]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    (hp.norm.const_mul B) (.of_forall fun ξ => by
      have hz := (tendsto_inv_atTop_zero.comp hlim).smul (tendsto_const_nhds (x := ξ))
      rw [zero_smul] at hz
      exact ((hg.continuousAt.tendsto.comp hz).mul_const _))
  simp_rw [scaled_power_integral (hr _)]
  simpa [P,ne_of_gt (hr _),integral_const_mul,total_power (A := window 1) measurableSet_ball measure_ball_lt_top.ne] using ht

/-- The fixed sum of all the color indicators gives a pointwise lower bound
on their combined spectral energy, with the factor one ninth. -/
theorem palette_power_lower (C : ColorClasses 9) (R : ℝ) (ξ : Space) :
    powerSpectrum (window R) ξ ≤ 9 * ∑ i, powerSpectrum (C.carrier i ∩ window R) ξ := by
  classical
  let K := window R
  let A (i : Fin 9) := C.carrier i ∩ K
  let f (i : Fin 9) := indicatorC (A i)
  have hm (i) : MeasurableSet (A i) := (C.measurable i).inter measurableSet_ball
  have hv (i) : volume (A i) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hsum : (fun x => ∑ i, f i x) =ᵐ[volume] indicatorC K := by
    filter_upwards [C.cover] with x hx
    by_cases h : x ∈ K
    · obtain ⟨j,hj⟩ := hx
      rw [Finset.sum_eq_single j]
      · simp [f,A,indicatorC,h,hj]
      · intro i _ hij
        have hni : x ∉ C.carrier i := fun hi => disjoint_left.mp (C.disjoint hij) hi hj
        simp [f,A,indicatorC,hni]
      · simp
    · simp [f,A,indicatorC,h]
  have Fsum : 𝓕 (indicatorC K) ξ = ∑ i, 𝓕 (f i) ξ := by
    simp_rw [Real.fourier_eq]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [hsum] with x hx
      rw [← hx, Finset.smul_sum]
    · intro i _
      apply (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar (innerSL ℝ).continuous₂ _).2
      exact memLp_one_iff_integrable.mp (memLp_indicator_const 1 (hm i).nullMeasurableSet 1 (.inr (hv i)))
  have ht := norm_sum_le (s := Finset.univ) (f := fun i => 𝓕 (f i) ξ)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 9 => (1:ℝ)) (fun i => ‖𝓕 (f i) ξ‖)
  change ‖𝓕 (indicatorC K) ξ‖^2 ≤ 9*∑ i, ‖𝓕 (f i) ξ‖^2
  rw [Fsum]
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by simpa using hs)

end
end Lemmata.ThreeSpaceColorBounds
