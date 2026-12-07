module

public import Lemmata.ThreeSpaceColorBounds.Radial
public import Lemmata.ThreeSpaceColorBounds.Multiplier
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Stationarity of the radial autocorrelation at a forbidden distance -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring MeasureTheory Set Real Filter Asymptotics
open scoped ENNReal Topology
noncomputable section

def frequency (ξ : Space) : ℝ := 2*π*‖ξ‖

private theorem deriv_sinc (r t : ℝ) :
    HasDerivAt (fun y : ℝ => y*sinc (y*t)) (cos (r*t)) r := by
  by_cases ht : t = 0
  · simp only [ht,mul_zero,sinc_zero,mul_one,cos_zero]
    exact hasDerivAt_id r
  have he (y : ℝ) : y*sinc (y*t) = sin (y*t)/t := by
    by_cases hy : y = 0
    · simp [hy]
    · rw [sinc_of_ne_zero (mul_ne_zero hy ht)]; field_simp
  simp_rw [he]
  convert (((hasDerivAt_id r).mul_const t).sin.div_const t) using 1 <;> simp [ht]

theorem wave_derivative {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s*hits A s)
      (∫ ξ, cos (r*frequency ξ)*powerSpectrum A ξ) r := by
  let F (s : ℝ) (ξ : Space) := (s*sinc (s*frequency ξ))*powerSpectrum A ξ
  let D (s : ℝ) (ξ : Space) := cos (s*frequency ξ)*powerSpectrum A ξ
  have pw := integrable_power hA hv
  have hc : Continuous frequency := by unfold frequency; fun_prop
  have intF (s : ℝ) : Integrable (F s) := by
    have hm : AEStronglyMeasurable (F s) volume :=
      (show Continuous (fun ξ => s*sinc (s*frequency ξ)) by fun_prop (disch := assumption)).aestronglyMeasurable.mul pw.aestronglyMeasurable
    apply (pw.norm.const_mul |s|).mono' (show AEStronglyMeasurable (F s) volume from hm)
    exact .of_forall fun ξ => by
      simp only [F,Real.norm_eq_abs,abs_mul]
      gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)
  have bound (s : ℝ) (ξ : Space) : ‖D s ξ‖ ≤ ‖powerSpectrum A ξ‖ := by
    simp only [D,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  have diff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (s := univ) (x₀ := r) univ_mem (.of_forall fun s => (intF s).aestronglyMeasurable) (intF r)
    ((continuous_cos.comp (continuous_const.mul hc)).aestronglyMeasurable.mul pw.aestronglyMeasurable)
    (.of_forall fun ξ s _ => bound s ξ) pw.norm
    (.of_forall fun ξ s _ => (deriv_sinc s (frequency ξ)).mul_const (powerSpectrum A ξ))).2
  apply diff.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  rw [hits_spectral hA hv hs.le, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ξ => by dsimp [F,frequency]; ring)

theorem hits_nonneg (A : Set Space) (r : ℝ) : 0 ≤ hits A r :=
  integral_nonneg fun _ => integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _

/-- The cosine moment of an independent class vanishes exactly. -/
theorem cosine_moment_zero {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) :
    (∫ ξ, cos (frequency ξ)*powerSpectrum A ξ) = 0 := by
  have hm : IsLocalMin (fun s => s*hits A s) 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with s hs
    change 1*hits A 1 ≤ s*hits A s
    rw [hits_one_zero hind, mul_zero]
    exact mul_nonneg hs.le (hits_nonneg _ _)
  simpa using hm.hasDerivAt_eq_zero (wave_derivative hA hv (by norm_num : (0:ℝ) < 1))

/-- For an individual finite-volume class the actual error is little-o of the
distance error at radius one. -/
theorem hits_littleO {A : Set Space} (hA : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) :
    (fun s => s*hits A s) =o[𝓝 (1:ℝ)] (fun s => s-1) := by
  have H := wave_derivative hA hv (by norm_num : (0:ℝ)<1)
  simp only [one_mul, cosine_moment_zero hA hv hind] at H
  simpa [hits_one_zero hind] using H.isLittleO

end
end Lemmata.ThreeSpaceColorBounds
