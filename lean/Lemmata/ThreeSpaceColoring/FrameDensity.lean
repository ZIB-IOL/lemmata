module

public import Lemmata.ThreeSpaceColoring.FourColors
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! # Independent spherical representatives from simultaneous small rotations -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

instance : HasBesicovitchCovering FrameGroup := by
  obtain ⟨N,t,ht,h⟩ := HasBesicovitchCovering.no_satelliteConfig (α := Space →L[ℝ] Space)
  exact ⟨N,t,ht,⟨fun s => h.false ⟨fun i => (s.c i).val,s.r,s.rpos,s.h,s.hlast,s.inter⟩⟩⟩

theorem frame_dist_right (U V W : FrameGroup) : dist (U*W) (V*W) = dist U V := by
  have le (a b c : FrameGroup) : dist (a*c) (b*c) ≤ dist a b := by
    change dist (a.val*c.val) (b.val*c.val) ≤ dist a.val b.val
    rw [dist_eq_norm,dist_eq_norm]
    rw [← sub_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [mul_apply_eq_comp,Function.comp_apply,Unitary.norm_map] using
      (a.val-b.val).le_opNorm (c.val x)
  exact le_antisymm (le _ _ _) (by simpa only [mul_assoc,mul_inv_cancel,mul_one] using le (U*W) (V*W) W⁻¹)

/-- Fractions in a common parameter window obey the pair inequality whenever
the two parameter events are almost everywhere disjoint. -/
theorem window_fraction_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B S T : Set X} (hB : MeasurableSet B) (hT : MeasurableSet T) (hfin : μ B ≠ ⊤)
    (hpos : 0 < μ.real B) (hd : ∀ᵐ u ∂μ, ¬ (u ∈ S ∧ u ∈ T)) :
    μ.real (S ∩ B) / μ.real B + μ.real (T ∩ B) / μ.real B ≤ 1 := by
  rw [← add_div,div_le_one hpos]
  have hdis : AEDisjoint μ (S∩B) (T∩B) := by
    apply measure_mono_null (t := S ∩ T) (fun u hu => ⟨hu.1.1, hu.2.1⟩)
    change μ {u | u ∈ S ∧ u ∈ T} = 0
    simpa only [not_not] using ae_iff.mp hd
  rw [← measureReal_union₀ ((hT.inter hB).nullMeasurableSet) hdis
    (measure_ne_top_of_subset inter_subset_right hfin) (measure_ne_top_of_subset inter_subset_right hfin)]
  exact measureReal_mono (union_subset inter_subset_right inter_subset_right) hfin

/-- Proportion of frames near the identity carrying the point into the given class. -/
@[expose] noncomputable def frameFraction (S : Set UnitSphere) (r : ℝ) (x : UnitSphere) : ℝ :=
  frameLaw.real (((fun U => rotate U x) ⁻¹' S) ∩ closedBall 1 r) / frameLaw.real (closedBall 1 r)

theorem measurable_frameFraction {S : Set UnitSphere} (hS : MeasurableSet S) (r : ℝ) :
    Measurable (frameFraction S r) := by
  let T : Set (UnitSphere × FrameGroup) := {p | rotate p.2 p.1 ∈ S ∧ p.2 ∈ closedBall 1 r}
  have hm : MeasurableSet T := (hS.preimage (continuous_rotate.measurable.comp measurable_swap)).inter
    (measurableSet_closedBall.preimage measurable_snd)
  exact (measurable_measure_prodMk_left (ν := frameLaw) hm).ennreal_toReal.div_const _

private theorem frameFraction_orbit (S : Set UnitSphere) (r : ℝ) (U : FrameGroup) :
    frameFraction S r (rotate U northPole) =
      frameLaw.real (((fun V => rotate V northPole) ⁻¹' S) ∩ closedBall U r) /
        frameLaw.real (closedBall U r) := by
  have he : (· * U) ⁻¹' closedBall U r = closedBall 1 r := by
    ext V
    change dist (V*U) U ≤ r ↔ dist V 1 ≤ r
    rw [← frame_dist_right V 1 U,one_mul]
  simp only [frameFraction,measureReal_def]
  rw [← measure_preimage_mul_right frameLaw U (((fun V => rotate V northPole) ⁻¹' S) ∩ closedBall U r),
    ← measure_preimage_mul_right frameLaw U (closedBall U r),preimage_inter,he]
  rfl

/-- At almost every point of a Borel set the fraction of small rotations
preserving membership tends to one. -/
theorem ae_frameFraction_one {S : Set UnitSphere} (hS : MeasurableSet S) :
    ∀ᵐ x ∂surface, x ∈ S →
      Tendsto (fun n : ℕ => frameFraction S (1/((n:ℝ)+1)) x) atTop (𝓝 1) := by
  let T := (fun U : FrameGroup => rotate U northPole) ⁻¹' S
  have hT := hS.preimage (measurePreserving_orbit northPole).measurable
  have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n => by change 0<1/((n:ℝ)+1); positivity⟩
  rw [← frame_orbit_law northPole]
  apply (ae_map_iff (measurePreserving_orbit northPole).measurable.aemeasurable (p := fun x => x ∈ S → _) (by
    simp only [imp_iff_not_or]
    exact hS.compl.union (measurableSet_tendsto (𝓝 1) (fun n : ℕ => measurable_frameFraction hS (1/((n:ℝ)+1)))))).mpr
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet frameLaw hT] with U hU
  intro hu
  have hmem : U ∈ T := hu
  have hlim : Tendsto (fun r => frameLaw (T ∩ closedBall U r) / frameLaw (closedBall U r)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [show U ∈ (fun V : FrameGroup => rotate V northPole) ⁻¹' S from hu, indicator_of_mem,Pi.one_apply] using hU
  simpa only [Function.comp_def,frameFraction_orbit,measureReal_def,ENNReal.toReal_div,ENNReal.toReal_one,T] using
    (ENNReal.continuousAt_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).tendsto.comp (hlim.comp hs)

/-- A weakly proper Borel coloring admits disjoint Borel cores that cover
almost every point and are proper for every unit pair of their members. -/
theorem ae_cores_of_weak_sphere {k : ℕ} (c : UnitSphere → Fin k) (hm : Measurable c)
    (hc : WeakSphereColoring c) : ∃ C : SpherePalette k, ∀ i, C.carrier i =ᵐ[surface] c ⁻¹' {i} := by
  classical
  let S (i : Fin k) := c ⁻¹' {i}
  have hS (i) : MeasurableSet (S i) := (measurableSet_singleton i).preimage hm
  let D (i : Fin k) := S i ∩ {x | Tendsto (fun n : ℕ => frameFraction (S i) (1/((n:ℝ)+1)) x) atTop (𝓝 1)}
  refine ⟨⟨D,fun i => (hS i).inter (measurableSet_tendsto _ (fun n => measurable_frameFraction (hS i) _)),
    fun i j hij => disjoint_left.mpr fun x hx hy => hij (hx.1.symm.trans hy.1),?_,?_⟩,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun i => ae_frameFraction_one (hS i))] with x hx
    exact ⟨c x,rfl,hx _ rfl⟩
  · intro i x hx y hy he
    have H (n : ℕ) : frameFraction (S i) (1/((n:ℝ)+1)) x + frameFraction (S i) (1/((n:ℝ)+1)) y ≤ 1 := by
      apply window_fraction_pair measurableSet_closedBall ((hS i).preimage (measurePreserving_orbit y).measurable)
        (measure_ne_top _ _)
      · exact ENNReal.toReal_pos (measure_closedBall_pos frameLaw 1 (by positivity)).ne' (measure_ne_top _ _)
      · exact (hc.edge he).mono fun U hu hh => hu (hh.1.trans hh.2.symm)
    have hh := le_of_tendsto' (hx.2.add hy.2) H
    norm_num at hh
  · intro i
    filter_upwards [ae_frameFraction_one (hS i)] with x hx
    exact propext ⟨fun h => h.1,fun h => ⟨h,hx h⟩⟩

theorem cores_of_weak_sphere {k : ℕ} (c : UnitSphere → Fin k) (hm : Measurable c)
    (hc : WeakSphereColoring c) : Nonempty (SpherePalette k) :=
  ⟨(ae_cores_of_weak_sphere c hm hc).choose⟩

end Lemmata.ThreeSpaceColoring
