module

public import Lemmata.ThreeSpaceNine.OneSidedTraces
public import Lemmata.ThreeSpaceNine.SurfaceCaps

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

noncomputable def axisHeight (p u : UnitSphere) := ⟪(u:Space),(p:Space)⟫

theorem axisHeight_rotate_latitude (V : FrameGroup) (t : AngularCircle) {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) :
    axisHeight (rotate V northPole) (rotate V (sphereLatitude (b,t))) = b := by
  change ⟪Unitary.linearIsometryEquiv V (sphereLatitude (b,t):Space),Unitary.linearIsometryEquiv V (northPole:Space)⟫ = _
  rw [LinearIsometryEquiv.inner_map_map]
  simp [northPole,EuclideanSpace.inner_single_right,sphereLatitude,latitude,min_eq_right hb.2,max_eq_right hb.1]

theorem surface_axisHeight_level_null (p : UnitSphere) (b : ℝ) :
    surface {u | axisHeight p u = b} = 0 := by
  have H := (measurePreserving_inner_height p).measure_preimage (s := {b}) (measurableSet_singleton b).nullMeasurableSet
  have he : {u | axisHeight p u = b} = (fun u : UnitSphere => ⟪(p:Space),(u:Space)⟫) ⁻¹' {b} := by
    ext u
    change ⟪(u:Space),(p:Space)⟫ = b ↔ ⟪(p:Space),(u:Space)⟫ = b
    rw [real_inner_comm]
  rw [he]
  simpa only [heightLaw,
    Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton b),measure_inter_null_of_null_left _ (measure_singleton b),
    smul_zero] using H

/-- Two open half-strips excluding a label give a neighborhood of essential absence,
because their common latitude has zero surface area. -/
theorem outside_support_of_half_strips {A : Set UnitSphere} {p z : UnitSphere}
    (h : ∀ᶠ u in 𝓝 z, axisHeight p u ≠ 1/2 → u ∉ A) : z ∉ (surface.restrict A).support := by
  obtain ⟨O,hO,ho,hz⟩ := _root_.mem_nhds_iff.mp h
  have hn : surface (O ∩ A) = 0 := measure_mono_null (t := {u | axisHeight p u = 1/2})
    (fun u hu => by by_contra he; exact hO hu.1 he hu.2) (surface_axisHeight_level_null p _)
  intro hs
  have ht := (mem_support_iff_forall _).mp hs O (ho.mem_nhds hz)
  rw [Measure.restrict_apply ho.measurableSet,hn] at ht
  exact ht.false

theorem trace_latitude_limit {U : ℕ → FrameGroup} {b : ℕ → ℝ} {V : FrameGroup}
    (hU : Tendsto U atTop (𝓝 V)) (hb : Tendsto b atTop (𝓝 (1/2))) (t : AngularCircle) :
    Tendsto (fun n => rotate (U n) (sphereLatitude (b n,t))) atTop (𝓝 (rotate V (neighborCircle t))) := by
  have he : sphereLatitude ((1/2:ℝ),t) = neighborCircle t := by
    apply Subtype.ext; change latitude _ _ = latitude _ _; norm_num
  rw [← he]
  exact continuous_rotate.continuousAt.tendsto.comp
    (hU.prodMk_nhds (continuous_sphereLatitude.continuousAt.tendsto.comp (hb.prodMk_nhds tendsto_const_nhds)))

theorem IsAngularTraceAt.zero_of_local_absence {k : ℕ} {C : SpherePalette k} {T : AngularTrace k}
    {V : FrameGroup} (ht : IsAngularTraceAt C V T) (i : Fin k)
    {S : Set AngularCircle} (hm : MeasurableSet S)
    (hz : ∀ t ∈ S, ∀ᶠ u in 𝓝 (rotate V (neighborCircle t)), u ∉ C.carrier i) :
    ∀ᵐ t ∂angleLaw, t ∈ S → T.mass i t = 0 := by
  obtain ⟨U,b,hU,hb,_,hw⟩ := ht
  exact circle_weak_zero_on (hw i) hm (.of_forall fun t h => (trace_latitude_limit hU hb t).eventually (hz t h))

/-- The trace from one side respects every local exclusion on that side. -/
theorem OneSidedTrace.zero_of_strip {k : ℕ} {C : SpherePalette k} {V : FrameGroup} {s : Bool}
    {T : AngularTrace k} (h : OneSidedTrace C V s T) (i : Fin k) {S : Set AngularCircle}
    (hm : MeasurableSet S) (hz : ∀ t ∈ S, ∀ᶠ u in 𝓝 (rotate V (neighborCircle t)),
      (if s then 1/2 < axisHeight (rotate V northPole) u else axisHeight (rotate V northPole) u < 1/2) → u ∉ C.carrier i) :
    ∀ᵐ t ∂angleLaw, t ∈ S → T.mass i t = 0 := by
  obtain ⟨b,hb,hs,_,hw⟩ := h
  apply circle_weak_zero_on (hw i) hm
  apply Eventually.of_forall
  intro t ht
  have hI : Icc (-1:ℝ) 1 ∈ 𝓝 (1/2:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [(trace_latitude_limit (U := fun _ => V) tendsto_const_nhds hb t).eventually (hz t ht),
    hb.eventually hI] with n hn hI
  apply hn
  rw [axisHeight_rotate_latitude V t hI]
  exact hs n

end Lemmata.ThreeSpaceNine
