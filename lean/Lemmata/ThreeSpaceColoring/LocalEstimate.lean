module

public import Lemmata.ThreeSpaceColoring.SecondDifference
public import Lemmata.ThreeSpaceColoring.Translation

/-! # Local second moments on an independent color class -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

/-- Spherical averages of indicators agree with the surface measure of the section. -/
theorem sphericalMean_indicator {A : Set Space} (hA : MeasurableSet A) (x : Space) :
    sphericalMean (A.indicator (fun _ => (1 : ℂ))) x = (sphereAverage A x : ℂ) := by
  classical
  rw [sphericalMean, directionLaw, integral_map_of_stronglyMeasurable (f := fun u : Space => A.indicator (fun _ => (1 : ℂ)) (x+u)) measurable_subtype_coe
    (((measurable_const.indicator hA).comp (measurable_const.add measurable_id)).stronglyMeasurable)]
  have he (u : UnitSphere) : A.indicator (fun _ => (1 : ℂ)) (x+u) =
      (sectionClass A x).indicator (fun _ => (1 : ℂ)) u := by
    by_cases h : x+(u : Space) ∈ A <;> simp [h, sectionClass, Set.indicator]
  simp_rw [he]
  rw [integral_indicator (measurableSet_sectionClass hA x), setIntegral_const]
  simp [sphereAverage]

private theorem sphericalMean_indicator_memLp {B : Set Space} (hB : MeasurableSet B)
    (hfin : volume B ≠ ⊤) : MemLp (sphericalMean (B.indicator (fun _ => (1 : ℂ)))) 2 := by
  let f := B.indicator (fun _ => (1 : ℂ))
  have hm : Measurable f := measurable_const.indicator hB
  have h1 : Integrable f := memLp_one_iff_integrable.mp (memLp_indicator_const 1 hB.nullMeasurableSet 1 (.inr hfin))
  have hg1 := integrable_sphericalMean hm h1
  apply (memLp_two_iff_integrable_sq_norm hg1.aestronglyMeasurable).mpr
  apply hg1.norm.mono' (hg1.aestronglyMeasurable.norm.pow _) (.of_forall ?_)
  intro x
  have hn : ‖sphericalMean f x‖ = sphereAverage B x := by
    rw [sphericalMean_indicator hB, Complex.norm_real, Real.norm_of_nonneg (sphereAverage_nonneg _ _)]
  change ‖‖sphericalMean f x‖^2‖ ≤ ‖sphericalMean f x‖
  rw [Real.norm_of_nonneg (sq_nonneg _), hn]
  simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left (sphereAverage_le_one B x) (sphereAverage_nonneg B x)

/-- Truncating a color at distance two from $K$ preserves every unit-sphere
average whose center is within one of a specified point of $K$. -/
theorem sphereAverage_localize {A K : Set Space} {x h : Space} (hx : x ∈ K) (hh : ‖h‖ ≤ 1) :
    sphereAverage (A ∩ cthickening 2 K) (x+h) = sphereAverage A (x+h) := by
  apply congrArg surface.real
  ext u
  change (x+h+(u : Space) ∈ A ∧ x+h+(u : Space) ∈ cthickening 2 K) ↔ _
  have hu : ‖(u : Space)‖ = 1 := by simp
  have hd : dist (x+h+(u : Space)) x ≤ 2 := by
    rw [add_assoc, dist_eq_norm, add_sub_cancel_left]
    linarith [norm_add_le h (u : Space)]
  exact and_iff_left (mem_cthickening_of_dist_le _ x 2 K hx hd)

/-- A positive spherical average vanishes on the color. Thus on the color its
forward shift is bounded by the centered second difference of the truncated average. -/
theorem ColorClasses.spherical_translation_estimate {k : ℕ} (C : ColorClasses k)
    (i : Fin k) (K : Set Space) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ h : Space, ‖h‖ ≤ 2*r →
      (∫ x in K, (C.carrier i).indicator (fun _ => (1 : ℝ)) x *
        sphereAverage (C.carrier i) (x+h)^2) ≤ δ*r^2 := by
  let A := C.carrier i
  let B := A ∩ cthickening 2 K
  let f := B.indicator (fun _ => (1 : ℂ))
  have hB : MeasurableSet B := (C.measurable i).inter isClosed_cthickening.measurableSet
  have hfin : volume B ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hK.cthickening.measure_lt_top.ne
  have hm : Measurable f := measurable_const.indicator hB
  have h1 : Integrable f := memLp_one_iff_integrable.mp (memLp_indicator_const 1 hB.nullMeasurableSet 1 (.inr hfin))
  have h2 : MemLp f 2 := memLp_indicator_const 2 hB.nullMeasurableSet 1 (.inr hfin)
  have hg := sphericalMean_indicator_memLp hB hfin
  have he (x : Space) : sphericalMean f x = (sphereAverage B x : ℂ) := sphericalMean_indicator hB x
  have hlimit := tendsto_frequency_energy h1 h2
  filter_upwards [hlimit.eventually_lt_const hδ, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with r hbound hr hr1
  change 0 < r at hr
  intro h hh
  have hsmall : ‖h‖ ≤ 1 := by linarith
  let D := secondDifference (sphericalMean f) h
  have hD : Integrable (fun x => ‖D x‖^2) := (memLp_two_iff_integrable_sq_norm
    (secondDifference_memLp hg h).aestronglyMeasurable).mp (secondDifference_memLp hg h)
  have hle (x : Space) (hx : x ∈ K) :
      A.indicator (fun _ => (1 : ℝ)) x * sphereAverage A (x+h)^2 ≤ ‖D x‖^2 := by
    classical
    by_cases ha : x ∈ A
    · have h0 : sphereAverage B x = 0 := by
        simpa using (sphereAverage_localize (A := A) (h := (0 : Space)) hx (by simp)).trans
          (by simpa using C.sphereAverage_eq_zero ha)
      have hd : D x = ((sphereAverage A (x+h) + sphereAverage B (x+(-h)) : ℝ) : ℂ) := by
        simp [D, secondDifference, he, h0, show sphereAverage B (x+h) = _ from sphereAverage_localize hx hsmall]
      rw [indicator_of_mem ha, one_mul, hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sphereAverage_nonneg B (x+(-h)), sq_nonneg (sphereAverage B (x+(-h))),
        mul_nonneg (sphereAverage_nonneg A (x+h)) (sphereAverage_nonneg B (x+(-h)))]
    · simp [ha]
  have hmeas : Measurable (fun x => A.indicator (fun _ => (1 : ℝ)) x * sphereAverage A (x+h)^2) :=
    (measurable_const.indicator (C.measurable i)).mul (((measurable_sphereAverage (C.measurable i)).comp
      (measurable_id.add measurable_const)).pow_const 2)
  have hnon (x : Space) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x * sphereAverage A (x+h)^2 :=
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  have hp := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hle
  have hi := hD.integrableOn.mono' hmeas.aestronglyMeasurable (hp.mono fun x h =>
    (Real.norm_of_nonneg (hnon x)).symm ▸ h)
  calc
    _ ≤ ∫ x in K, ‖D x‖^2 := integral_mono_ae hi hD.integrableOn hp
    _ ≤ ∫ x, ‖D x‖^2 := setIntegral_le_integral hD (.of_forall fun _ => sq_nonneg _)
    _ ≤ _ := (secondDifference_energy_le hm h1 h2 hg hr hh).trans (by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left hbound.le (sq_nonneg _))

/-- The translation estimate for a seven-class palette. -/
theorem spherical_translation_estimate : SphericalTranslationEstimate :=
  fun C => C.spherical_translation_estimate

/-- The remaining spherical obstruction suffices for the measurable lower bound. -/
theorem measurableLowerBound_of_uniformSphereExclusion (hs : UniformSphereExclusion) :
    MeasurableLowerBound :=
  measurableLowerBound_of_spherical_estimates hs spherical_translation_estimate

end Lemmata.ThreeSpaceColoring
