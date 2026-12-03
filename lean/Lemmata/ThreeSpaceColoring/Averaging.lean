module

public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Normalized translation averages -/

public section

namespace Lemmata.ThreeSpaceColoring

open Set Metric MeasureTheory Filter
open scoped ENNReal

/-- Uniform measure on the ball of offsets. -/
@[expose] noncomputable def ballLaw (r : ℝ) : Measure Space :=
  (volume (closedBall (0 : Space) r))⁻¹ • volume.restrict (closedBall 0 r)

theorem ballLaw_probability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (ballLaw r) := by
  refine ⟨?_⟩
  simp only [ballLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne

theorem ballLaw_ac (r : ℝ) : ballLaw r ≪ volume :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous

/-- Average a function over translations of the center. -/
@[expose] noncomputable def smooth (r : ℝ) (g : Space → ℝ) (x : Space) : ℝ :=
  ∫ v, g (x + v) ∂ballLaw r

theorem measurable_smooth {r : ℝ} (hr : 0 < r) {g : Space → ℝ} (hg : Measurable g) :
    Measurable (smooth r g) := by
  let := ballLaw_probability hr
  exact ((hg.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := ballLaw r)).measurable

theorem smooth_indicator {A : Set Space} (hA : MeasurableSet A) (r : ℝ) (x : Space) :
    smooth r (A.indicator (fun _ => (1 : ℝ))) x = ballDensity A r x := by
  let T := (x + ·) ⁻¹' A
  have hT : MeasurableSet T := hA.preimage (measurable_const.add measurable_id)
  have he (v : Space) : A.indicator (fun _ => (1 : ℝ)) (x + v) = T.indicator 1 v := by
    classical
    by_cases h : x + v ∈ A <;> simp [T, Set.indicator, h]
  rw [smooth, density_translate]
  simp_rw [he]
  rw [integral_indicator_one hT]
  simp [ballLaw, measureReal_def, Measure.restrict_apply hT, T, div_eq_inv_mul]

theorem integrable_translated_sphereAverage {A : Set Space} (hA : MeasurableSet A) (x : Space)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun v => sphereAverage A (x + v)) (ballLaw r) := by
  let := ballLaw_probability hr
  exact Integrable.of_bound ((measurable_sphereAverage hA).comp
    (measurable_const.add measurable_id)).aestronglyMeasurable 1
    (.of_forall fun v => by simpa [Real.norm_eq_abs, abs_of_nonneg (sphereAverage_nonneg _ _)]
      using sphereAverage_le_one A (x + v))

theorem smooth_sphereAverage_mem_Icc {A : Set Space} (hA : MeasurableSet A)
    {r : ℝ} (hr : 0 < r) (x : Space) : smooth r (sphereAverage A) x ∈ Icc 0 1 := by
  let := ballLaw_probability hr
  refine ⟨integral_nonneg (fun _ => sphereAverage_nonneg _ _), ?_⟩
  simpa [smooth] using integral_mono (integrable_translated_sphereAverage hA x hr)
    (integrable_const (1 : ℝ)) (fun v => sphereAverage_le_one A (x+v))

/-- The uniform spherical lower bound holds after smoothing at every center. -/
theorem pointwise_smoothed_triples (h : UniformSphereExclusion) (C : ColorClasses 7) :
    ∃ η : ℝ, 0 < η ∧ ∀ r > 0, ∀ x : Space, ∀ i j l : Fin 7, i ≠ j → i ≠ l → j ≠ l →
      η ≤ smooth r (sphereAverage (C.carrier i)) x + smooth r (sphereAverage (C.carrier j)) x +
        smooth r (sphereAverage (C.carrier l)) x := by
  obtain ⟨η, hη, hae⟩ := ae_sphereAverage_triples h C
  refine ⟨η, hη, ?_⟩
  intro r hr x i j l hij hil hjl
  let := ballLaw_probability hr
  have hall := (eventually_add_left_iff volume x).mpr hae
  have hint (i : Fin 7) := integrable_translated_sphereAverage (C.measurable i) x hr
  have he : ∀ᵐ v ∂ballLaw r, η ≤ sphereAverage (C.carrier i) (x+v) +
      sphereAverage (C.carrier j) (x+v) + sphereAverage (C.carrier l) (x+v) :=
    (hall.mono fun _ hv => hv i j l hij hil hjl).filter_mono (ballLaw_ac r).ae_le
  calc
    η = ∫ _ : Space, η ∂ballLaw r := by simp
    _ ≤ _ := integral_mono_ae (integrable_const η) (((hint i).add (hint j)).add (hint l)) he
    _ = _ := by
      unfold smooth
      rw [← integral_add (hint i) (hint j)]
      exact integral_add ((hint i).add (hint j)) (hint l)

end Lemmata.ThreeSpaceColoring
