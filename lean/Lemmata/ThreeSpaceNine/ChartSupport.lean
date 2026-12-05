module

public import Lemmata.ThreeSpaceNine.StereoMeasure
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

noncomputable def chartSphere (V : FrameGroup) (z : ℂ) : UnitSphere := rotate V (fromPlane z)
noncomputable def chartPlane (V : FrameGroup) (p : UnitSphere) : ℂ := toPlane (rotate V⁻¹ p)

theorem continuous_chartSphere (V : FrameGroup) : Continuous (chartSphere V) :=
  continuous_rotate.comp (continuous_const.prodMk continuous_fromPlane)

private theorem inv_frame_ne {V : FrameGroup} {p : UnitSphere} (h : p ≠ rotate V northPole) :
    rotate V⁻¹ p ≠ northPole := by
  intro he
  have H := congrArg (rotate V) he
  rw [← rotate_mul,mul_inv_cancel] at H
  exact h H

theorem chartSphere_plane {V : FrameGroup} {p : UnitSphere} (h : p ≠ rotate V northPole) :
    chartSphere V (chartPlane V p) = p := by
  unfold chartSphere chartPlane
  rw [fromPlane_toPlane (inv_frame_ne h),← rotate_mul,mul_inv_cancel]; rfl

theorem continuousAt_chartPlane {V : FrameGroup} {p : UnitSphere} (h : p ≠ rotate V northPole) :
    ContinuousAt (chartPlane V) p :=
  (continuousAt_toPlane (inv_frame_ne h)).comp
    (continuous_rotate.comp (continuous_const.prodMk continuous_id)).continuousAt

theorem nonsingular_chartPlane (V : FrameGroup) : QuasiMeasurePreserving (chartPlane V) surface volume :=
  (show QuasiMeasurePreserving toPlane surface volume from
    ⟨measurable_toPlane,Measure.absolutelyContinuous_of_le stereoLaw_le_volume⟩).comp
      (measurePreserving_rotate V⁻¹).quasiMeasurePreserving

theorem nonsingular_chartSphere (V : FrameGroup) : QuasiMeasurePreserving (chartSphere V) volume surface :=
  (measurePreserving_rotate V).quasiMeasurePreserving.comp quasiMeasurePreserving_fromPlane

/-- Stereographic projection carries an essential support point to the
essential support of the class restricted to any open chart window containing it. -/
theorem chartPlane_mem_support {V : FrameGroup} {p : UnitSphere} (hne : p ≠ rotate V northPole)
    {A : Set UnitSphere} (hp : p ∈ (surface.restrict A).support)
    {D : Set ℂ} (ho : IsOpen D) (hz : chartPlane V p ∈ D) :
    chartPlane V p ∈ (volume.restrict (D ∩ chartSphere V ⁻¹' A)).support := by
  apply (Metric.nhds_basis_ball.mem_measureSupport).mpr
  intro r hr
  let B := ball (chartPlane V p) r
  let O := D ∩ B
  have hO := ho.inter (isOpen_ball (x := chartPlane V p) (ε := r))
  have hmem : chartPlane V ⁻¹' O ∈ 𝓝 p := continuousAt_chartPlane hne (hO.mem_nhds ⟨hz,mem_ball_self hr⟩)
  have H := (mem_support_iff_forall _).mp hp _ hmem
  rw [Measure.restrict_apply ((nonsingular_chartPlane V).measurable hO.measurableSet)] at H
  rw [Measure.restrict_apply measurableSet_ball]
  by_contra! h
  have hzero := nonpos_iff_eq_zero.mp h
  have hn := (nonsingular_chartPlane V).ae (measure_eq_zero_iff_ae_notMem.mp hzero)
  apply H.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hn,measure_eq_zero_iff_ae_notMem.mp (surface_singleton (rotate V northPole))] with u hu hne' hm
  exact hu ⟨hm.1.2,hm.1.1,by simpa only [mem_preimage,chartSphere_plane hne'] using hm.2⟩

end Lemmata.ThreeSpaceNine
