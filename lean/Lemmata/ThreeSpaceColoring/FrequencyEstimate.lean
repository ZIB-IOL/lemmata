module

public import Lemmata.ThreeSpaceColoring.Plancherel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A uniform estimate for the centered second-difference multiplier -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Real Filter FourierTransform
open scoped Topology

/-- A bound for the multiplier divided by the ball radius, uniform in direction. -/
@[expose] noncomputable def frequencyBound (r : ℝ) (ξ : Space) :=
  min 4 (4*r*(2*π*‖ξ‖)^2)

theorem frequencyBound_nonneg {r : ℝ} (hr : 0 ≤ r) (ξ : Space) : 0 ≤ frequencyBound r ξ :=
  le_min (by norm_num) (by positivity)

/-- The first cosine bound gives an integrable majorant after multiplying by sinc.
The quadratic cosine bound gives pointwise convergence to zero. -/
theorem cos_sinc_bound {r : ℝ} (hr : 0 < r) {h : Space} (hh : ‖h‖ ≤ 2*r) (ξ : Space) :
    |2 * (cos (2*π*inner ℝ h ξ) - 1) * sinc (2*π*‖ξ‖)| ≤ r * frequencyBound r ξ := by
  let a := 2*π*‖ξ‖
  let t := 2*π*inner ℝ h ξ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht : |t| ≤ 2*r*a := by
    change |(2*π)*inner ℝ h ξ| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π)]
    calc
      _ ≤ (2*π)*(‖h‖*‖ξ‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (2*π)*((2*r)*‖ξ‖) := by gcongr
      _ = _ := by dsimp [a]; ring
  have hlin : |cos t - 1| ≤ |t| := by simpa using abs_cos_sub_cos_le t 0
  have hquad : |cos t - 1| ≤ t^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x := t)]
  have hs : a * |sinc a| ≤ 1 := by
    by_cases hz : a = 0
    · simp [hz]
    · rw [sinc_of_ne_zero hz, abs_div, abs_of_nonneg ha]
      calc
        _ = |sin a| := by field_simp
        _ ≤ _ := abs_sin_le_one _
  change |2 * (cos t - 1) * sinc a| ≤ r * min 4 (4*r*a^2)
  rw [mul_min_of_nonneg _ _ hr.le, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_min
  · calc
      _ ≤ 2*(2*r*a)*|sinc a| := by gcongr; exact hlin.trans ht
      _ = (r*4)*(a*|sinc a|) := by ring
      _ ≤ r*4 := by simpa using mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ r*4)
  · calc
      _ ≤ 2*(t^2/2)*1 := by gcongr; exact abs_sinc_le_one _
      _ = |t|^2 := by rw [sq_abs]; ring
      _ ≤ (2*r*a)^2 := by gcongr
      _ = _ := by ring

/-- The frequency majorant tends to zero after integration against Fourier energy. -/
theorem tendsto_frequency_energy {f : Space → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    Tendsto (fun r : ℝ => ∫ ξ, (frequencyBound r ξ)^2 * ‖𝓕 f ξ‖^2) (𝓝[>] 0) (𝓝 0) := by
  have hF : Integrable (fun ξ => ‖𝓕 f ξ‖^2) := integrable_sq_norm_fourier h1 h2
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  have H := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Space))
    (l := 𝓝[>] (0 : ℝ)) (F := fun r ξ => (frequencyBound r ξ)^2 * ‖𝓕 f ξ‖^2)
    (f := fun _ => (0 : ℝ)) (bound := fun ξ => 16 * ‖𝓕 f ξ‖^2)
  simpa only [integral_zero] using H
    (.of_forall fun r => (show Continuous (fun ξ => (frequencyBound r ξ)^2 * ‖𝓕 f ξ‖^2) by
      unfold frequencyBound; fun_prop).aestronglyMeasurable)
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono fun r hr => .of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := min_le_left (4 : ℝ) (4*r*(2*π*‖ξ‖)^2)
      change frequencyBound r ξ ≤ 4 at this
      nlinarith [sq_nonneg (4 - frequencyBound r ξ),
        mul_nonneg (sub_nonneg.mpr this) (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (frequencyBound_nonneg hr.le ξ))])
    (hF.const_mul 16)
    (.of_forall fun ξ => by
      have hc : Continuous (fun r => (frequencyBound r ξ)^2 * ‖𝓕 f ξ‖^2) := by unfold frequencyBound; fun_prop
      simpa [frequencyBound] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))

end Lemmata.ThreeSpaceColoring
