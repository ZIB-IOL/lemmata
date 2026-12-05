module

public import Lemmata.ThreeSpaceColoring.LocalEstimate

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Metric Set Filter Asymptotics
open scoped Topology ENNReal

/-- Local color mass times the squared, unsmoothed unit-sphere average
has integral of smaller order than the square of the smoothing radius. -/
theorem weighted_sphere_mass_littleO {k : ℕ} (C : ColorClasses k) (i : Fin k)
    {K : Set Space} (hK : IsCompact K) :
    (fun r => ∫ x in K, ballDensity (C.carrier i) r x * sphereAverage (C.carrier i) x ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun r => r ^ 2) := by
  classical
  let A := C.carrier i
  let a := A.indicator (fun _ => (1 : ℝ))
  let g := sphereAverage A
  have ha : Measurable a := measurable_const.indicator (C.measurable i)
  have hg : Measurable g := measurable_sphereAverage (C.measurable i)
  have hg' (x) : g x ∈ Icc (0 : ℝ) 1 :=
    ⟨sphereAverage_nonneg _ _, sphereAverage_le_one _ _⟩
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [C.spherical_translation_estimate i _ hK.cthickening δ hδ,
    self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with r htrans hr hr1
  change 0 < r at hr
  let := ballLaw_probability hr
  let ν := (volume : Measure Space).restrict K
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hK.measure_lt_top⟩
  let f (x v : Space) := a (x + v) * g x ^ 2
  have hf : Integrable (Function.uncurry f) (ν.prod (ballLaw r)) := by
    apply Integrable.of_bound ((ha.comp (measurable_fst.add measurable_snd)).mul
      ((hg.comp measurable_fst).pow_const 2)).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    have hs := pow_le_one₀ (hg' p.1).1 (hg' p.1).2 (n := 2)
    change ‖a (p.1 + p.2) * g p.1 ^ 2‖ ≤ 1
    by_cases h : p.1 + p.2 ∈ A
    · simpa [a, h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g p.1))] using hs
    · simp [a, h]
  have he (x : Space) : ballDensity A r x * g x ^ 2 = ∫ v, f x v ∂ballLaw r := by
    rw [← smooth_indicator (C.measurable i), smooth, ← integral_mul_const]
  have hnon : 0 ≤ ∫ x in K, ballDensity A r x * g x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)
  change ‖∫ x in K, ballDensity A r x * g x ^ 2‖ ≤ δ * ‖r ^ 2‖
  rw [Real.norm_eq_abs, abs_of_nonneg hnon, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  simp_rw [he]
  rw [integral_integral_swap hf]
  calc
    _ ≤ ∫ _ : Space, δ * r ^ 2 ∂ballLaw r := by
      apply integral_mono_ae hf.swap.integral_prod_left (integrable_const _)
      have hball : ∀ᵐ v ∂ballLaw r, v ∈ closedBall (0 : Space) r :=
        (ae_restrict_mem measurableSet_closedBall).filter_mono (Measure.ae_smul_measure_le _)
      filter_upwards [hball] with v hv
      change (∫ x in K, a (x+v) * g x ^ 2) ≤ δ*r^2
      rw [mem_closedBall_zero_iff] at hv
      have hshift := shifted_moment_le (C.measurable i) hK hg hg' (hv.trans hr1.le) (0 : Space)
      simpa only [f, a, g, A, add_zero] using hshift.trans (htrans (0-v) (by
        rw [zero_sub, norm_neg]; linarith))
    _ = _ := by simp

end Lemmata.ThreeSpaceNine
