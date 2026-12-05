module

public import Lemmata.ThreeSpaceNine.SphereSum
public import Lemmata.ThreeSpaceNine.SphereTrace
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology symmDiff

/-- Translates of a finite-volume class vary continuously in measure under
any finite sampling law absolutely continuous with respect to volume. -/
theorem tendsto_translated_difference (ν : Measure Space) [IsFiniteMeasure ν] (hν : ν ≪ volume)
    {A : Set Space} (hA : MeasurableSet A) (hfin : volume A ≠ ⊤)
    {y : ℕ → Space} {x : Space} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => ν (((y n + ·) ⁻¹' A) ∆ ((x + ·) ⁻¹' A))) atTop (𝓝 0) := by
  let t (a : Space) : C(Space, Space) := ⟨(a + ·), continuous_const.add continuous_id⟩
  have ht : Continuous t := ContinuousMap.continuous_of_continuous_uncurry t continuous_add
  have h := tendsto_measure_symmDiff_preimage_nhds_zero ((ht.tendsto x).comp hy)
    (.of_forall fun n => measurePreserving_add_left volume (y n))
    (measurePreserving_add_left volume x) hA.nullMeasurableSet hfin
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (f := ν.rnDeriv volume) (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)).ne hε.ne'
  obtain ⟨δ',hδ',hδδ⟩ := exists_between hδ
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h δ' hδ'] with n hn
  rw [← Measure.setLIntegral_rnDeriv hν]
  exact (hd _ (hn.trans_lt hδδ)).le

/-- A trace at a spatial center is realized by weak convergence along translated
unit spheres of this particular spatial partition. -/
def IsTraceAt {k : ℕ} (C : ColorClasses k) (x : Space) (T : SphereTrace k) : Prop :=
  ∃ (y : ℕ → Space) (P : ℕ → SpherePalette k), Tendsto y atTop (𝓝 x) ∧
    (∀ n i, (P n).carrier i = sectionClass (C.carrier i) (y n)) ∧ ∀ i v,
      Tendsto (fun n => inner ℝ ((P n).vector i) v) atTop (𝓝 (inner ℝ (T.mass i) v))

/-- Each persistent face admits a trace in which its colors all vanish. -/
theorem PersistentAt.exists_avoiding_trace {k : ℕ} {C : ColorClasses k} {s : Finset (Fin k)}
    {x : Space} (hp : PersistentAt C s x) :
    ∃ T : SphereTrace k, IsTraceAt C x T ∧ ∀ i ∈ s, T.mass i = 0 := by
  obtain ⟨y,hy,P,hP,hvan⟩ := hp.avoiding_spheres
  obtain ⟨T,φ,hφ,hw⟩ := exists_sphere_trace P
  exact ⟨T, ⟨y ∘ φ, P ∘ φ, hy.comp hφ.tendsto_atTop, fun n => hP (φ n), hw⟩,
    fun i hi => trace_mass_zero (C := P ∘ φ) (hw i) ((hvan i hi).comp hφ.tendsto_atTop)⟩

/-- A positive trace coordinate excludes the same spatial color one unit
farther along an independent sphere direction. -/
theorem IsTraceAt.ambient_exclusion {k : ℕ} {C : ColorClasses k} {x : Space}
    {T : SphereTrace k} (ht : IsTraceAt C x T) (i : Fin k) :
    ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface,
      x + ((p.1 : Space) + (p.2 : Space)) ∈ C.carrier i → clipped (T.mass i) p.1 = 0 := by
  obtain ⟨y,P,hy,hP,hw⟩ := ht
  let μ := surface.prod surface
  let add (p : UnitSphere × UnitSphere) := (p.1 : Space) + (p.2 : Space)
  have hadd : Measurable add := by dsimp [add]; fun_prop
  let A := C.carrier i ∩ closedBall x 2
  have hA : MeasurableSet A := (C.measurable i).inter measurableSet_closedBall
  let B := (fun p => x + add p) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_const.add hadd)
  let ν := (μ.restrict B).map Prod.fst
  have hν : ν ≪ surface := ((absolutelyContinuous_of_le (μ.restrict_le_self (s := B))).map measurable_fst).trans
    (measurePreserving_fst (μ := surface) (ν := surface)).quasiMeasurePreserving.absolutelyContinuous
  have hd := tendsto_translated_difference (μ.map add) quasiMeasurePreserving_sphere_sum.absolutelyContinuous
    hA ((measure_mono inter_subset_right).trans_lt ((isCompact_closedBall x 2).measure_lt_top)).ne hy
  let D (n : ℕ) := ((y n + ·) ⁻¹' A) ∆ ((x + ·) ⁻¹' A)
  have hD (n) : MeasurableSet (D n) := (hA.preimage (measurable_const.add measurable_id)).symmDiff
    (hA.preimage (measurable_const.add measurable_id))
  have small (n) : ν ((P n).carrier i) ≤ (μ.map add) (D n) := by
    rw [show ν = _ from rfl, Measure.map_apply measurable_fst ((P n).measurable i),
      Measure.restrict_apply (measurable_fst ((P n).measurable i)), Measure.map_apply hadd (hD n)]
    apply measure_mono
    rintro ⟨u,v⟩ ⟨hu,hz⟩
    refine Or.inr ⟨hz, ?_⟩
    intro hyz
    rw [Set.mem_preimage, hP] at hu
    apply C.independent i (y n + (u : Space)) hu (y n + add (u,v)) hyz.1
    change dist (y n + (u : Space)) (y n + ((u : Space) + (v : Space))) = 1
    simp [dist_eq_norm]
  have hmass := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => bot_le) small
  have norm_bound {a : ℝ} (ha : a ∈ Icc 0 1) : ‖a‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ha.1] using ha.2
  have htest := tendsto_integral_of_ac_weak
    (fun n => ((P n).vector_range i).mono fun _ hv => norm_bound hv)
    ((T.range i).mono fun _ hv => norm_bound hv) (hw i) hν
  have hn (n) : ∫ u, ((P n).vector i) u ∂ν = (ν ((P n).carrier i)).toReal := by
    rw [integral_congr_ae (hν.ae_eq ((P n).vector_ae i)), integral_indicator ((P n).measurable i)]
    simp [measureReal_def]
  simp_rw [hn] at htest
  have hint : ∫ u, (T.mass i) u ∂ν = 0 := by
    simpa using tendsto_nhds_unique htest ((ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hmass)
  have hb : Integrable (fun u => (T.mass i) u) ν :=
    Integrable.of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable 1
      (hν.ae_le ((T.range i).mono fun _ h => norm_bound h))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (hν.ae_le ((T.range i).mono fun _ h => h.1)) hb).mp hint
  have hc : ∀ᵐ u ∂ν, clipped (T.mass i) u = 0 :=
    (hν.ae_eq (clipped_ae (T.range i))).trans hzero
  have hbzero := (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_eq_fun (measurable_clipped _) measurable_const)).mp hc
  filter_upwards [(ae_restrict_iff' hB).mp hbzero] with p hp
  intro hi
  apply hp
  refine ⟨hi, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  simpa [add] using (norm_add_le (p.1 : Space) (p.2 : Space)).trans (by norm_num)

end Lemmata.ThreeSpaceNine
