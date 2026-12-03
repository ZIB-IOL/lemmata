module

public import Lemmata.ThreeSpaceColoring.SmoothedMoment
public import Lemmata.ThreeSpaceColoring.Moments

/-! # From spherical translation estimates to the chromatic lower bound -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology

/-- A locally uniform estimate on translations from a color into its spherical average. -/
@[expose] def SphericalTranslationEstimate : Prop :=
  ∀ C : ColorClasses 7, ∀ i, ∀ K : Set Space, IsCompact K → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ h : Space, ‖h‖ ≤ 2*r →
      (∫ x in K, (C.carrier i).indicator (fun _ => (1 : ℝ)) x *
        sphereAverage (C.carrier i) (x+h)^2) ≤ δ*r^2

private theorem indicator_unit (A : Set Space) (x : Space) :
    A.indicator (fun _ => (1 : ℝ)) x ∈ Icc 0 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [hx]

private theorem weighted_square_integrable {K : Set Space} (hK : IsCompact K)
    {p b : Space → ℝ} (hp : Measurable p) (hb : Measurable b)
    (hp' : ∀ x, p x ∈ Icc 0 1) (hb' : ∀ x, b x ∈ Icc 0 1) :
    IntegrableOn (fun x => p x * (b x)^2) K := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  apply Integrable.of_bound (hp.mul (hb.pow_const 2)).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  change |p x * (b x)^2| ≤ 1
  rw [abs_of_nonneg (mul_nonneg (hp' x).1 (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hp' x).2 (sq_nonneg _)).trans
    (by simpa using pow_le_one₀ (hb' x).1 (hb' x).2 (n := 2))

/-- Changing variables enlarges the integration region by a fixed unit neighborhood. -/
theorem shifted_moment_le {A K : Set Space} (hA : MeasurableSet A) (hK : IsCompact K)
    {g : Space → ℝ} (hm : Measurable g) (hg : ∀ x, g x ∈ Icc 0 1)
    {v : Space} (hv : ‖v‖ ≤ 1) (w : Space) :
    (∫ x in K, A.indicator (fun _ => (1 : ℝ)) (x+v) * g (x+w)^2) ≤
      ∫ y in cthickening 1 K, A.indicator (fun _ => (1 : ℝ)) y * g (y+(w-v))^2 := by
  let f (y : Space) := A.indicator (fun _ => (1 : ℝ)) y * g (y+(w-v))^2
  have hi : IntegrableOn f (cthickening 1 K) := weighted_square_integrable hK.cthickening
    (measurable_const.indicator hA) (hm.comp (measurable_id.add measurable_const))
    (indicator_unit A) (fun y => hg _)
  have he := (measurePreserving_add_right volume v).setIntegral_image_emb
    (MeasurableEquiv.addRight v).measurableEmbedding f K
  calc
    _ = ∫ y in (· + v) '' K, f y := by
      have add_shift (x : Space) : x + v + (w - v) = x + w := by abel
      simpa only [f, add_shift] using he.symm
    _ ≤ _ := setIntegral_mono_set hi (.of_forall fun y => mul_nonneg (indicator_unit A y).1 (sq_nonneg _))
      (.of_forall (by
        rintro y ⟨x, hx, rfl⟩
        exact mem_cthickening_of_dist_le _ x 1 K hx (by simpa [dist_eq_norm] using hv)))

private theorem component_integrable (C : ColorClasses 7) (i : Fin 7) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => ballDensity (C.carrier i) r x *
      (smooth r (sphereAverage (C.carrier i)) x)^2) overlapRegion :=
  weighted_square_integrable isCompact_overlapRegion (continuous_ballDensity _ hr).measurable
    (measurable_smooth hr (measurable_sphereAverage (C.measurable i)))
    (fun _ => ⟨ballDensity_nonneg _ _ _, ballDensity_le_one _ hr _⟩)
    (smooth_sphereAverage_mem_Icc (C.measurable i) hr)

/-- The ball-smoothed moment keeps the same little-o estimate. -/
theorem smoothed_moment_littleO (h : SphericalTranslationEstimate) (C : ColorClasses 7)
    (i : Fin 7) : (fun r => ∫ x in overlapRegion, ballDensity (C.carrier i) r x *
      (smooth r (sphereAverage (C.carrier i)) x)^2) =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [h C i _ isCompact_overlapRegion.cthickening δ hδ,
    self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with r htrans hr hr1
  change 0 < r at hr
  have hnon := integral_nonneg (μ := volume.restrict overlapRegion) (fun x =>
    mul_nonneg (ballDensity_nonneg (C.carrier i) r x) (sq_nonneg (smooth r (sphereAverage (C.carrier i)) x)))
  rw [Real.norm_eq_abs, abs_of_nonneg hnon, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  apply smoothed_moment_le (C.measurable i) isCompact_overlapRegion.measure_lt_top.ne hr
    (measurable_sphereAverage (C.measurable i)) (fun x => ⟨sphereAverage_nonneg _ _, sphereAverage_le_one _ _⟩)
  intro v hv w hw
  rw [mem_closedBall_zero_iff] at hv hw
  exact (shifted_moment_le (C.measurable i) isCompact_overlapRegion
    (measurable_sphereAverage (C.measurable i)) (fun x => ⟨sphereAverage_nonneg _ _, sphereAverage_le_one _ _⟩)
    (hv.trans hr1.le) w).trans (htrans (w-v) (by linarith [norm_sub_le w v]))

/-- The two overlap estimates exclude even a partition defined only on a conull set. -/
theorem no_seven_cores_of_estimates (hs : UniformSphereExclusion)
    (ht : SphericalTranslationEstimate) (C : ColorClasses 7) : False := by
  obtain ⟨η, hη, hb⟩ := pointwise_smoothed_triples hs C
  apply overlap_volume_not_littleO C
  apply IsLittleO.of_bound
  intro δ hδ
  let τ := (1/20 : ℝ) * (η/3)^2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hf (i : Fin 7) := (smoothed_moment_littleO ht C i).def (show 0 < δ*τ/7 by positivity)
  filter_upwards [eventually_all.mpr hf, self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  let p (i : Fin 7) (x : Space) := ballDensity (C.carrier i) r x * (smooth r (sphereAverage (C.carrier i)) x)^2
  have hi (i) : IntegrableOn (p i) overlapRegion := component_integrable C i hpos
  have hj := overlap_volume_mul_le_moment (C := C) (r := r) (by norm_num : (0 : ℝ) < 1/20)
    hη (fun i => smooth r (sphereAverage (C.carrier i))) (fun x _ => hb r hpos x)
    (integrable_finsetSum _ (fun i _ => hi i))
  change τ * _ ≤ ∫ x in overlapRegion, ∑ i, p i x at hj
  rw [integral_finsetSum _ (fun i _ => hi i)] at hj
  have hu (i : Fin 7) : (∫ x in overlapRegion, p i x) ≤ δ*τ/7*r^2 := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] using hr i)
  have hh := hj.trans (Finset.sum_le_sum (fun i _ => hu i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg r)]
  apply le_of_mul_le_mul_left (a := τ) _ hτ
  linarith

/-- The spherical exclusion and the local translation estimate together rule out
a Lebesgue-measurable seven-coloring of three-space. -/
theorem measurableLowerBound_of_spherical_estimates (hs : UniformSphereExclusion)
    (ht : SphericalTranslationEstimate) : MeasurableLowerBound := by
  rintro ⟨c,hm,hp⟩
  obtain ⟨C⟩ := colorClasses_of_coloring hm hp
  exact no_seven_cores_of_estimates hs ht C

end Lemmata.ThreeSpaceColoring
