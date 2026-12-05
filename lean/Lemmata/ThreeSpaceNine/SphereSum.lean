module

public import Lemmata.ThreeSpaceColoring.WeakEdge
public import Mathlib.MeasureTheory.Function.Jacobian

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal

/-- A spatially conull property holds in almost every direction at almost
every positive radius. The radial Jacobian is positive away from zero. -/
theorem ae_radial_sections {P : Space → Prop} (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → ∀ᵐ u : UnitSphere ∂surface, P (r • (u : Space)) := by
  let μ := (volume : Measure Space)
  let d := Module.finrank ℝ Space - 1
  let e := (homeomorphUnitSphereProd Space).toMeasurableEquiv
  have hp := (measurePreserving_homeomorphUnitSphereProd μ).symm e
  have h0 := (ae_restrict_iff_subtype (measurableSet_singleton (0 : Space)).compl).mp
    (ae_restrict_of_ae h)
  have hc := hp.quasiMeasurePreserving.ae h0
  have hs : ∀ᵐ p ∂μ.toSphere.prod (volumeIoiPow d), P ((p.2.1 : ℝ) • (p.1 : Space)) := by
    simpa [d, e, homeomorphUnitSphereProd, homeomorphSphereProd_symm_apply_coe] using hc
  have hswap := (measurePreserving_swap (μ := volumeIoiPow d) (ν := μ.toSphere)).quasiMeasurePreserving.ae hs
  have hr : ∀ᵐ r ∂volumeIoiPow d, ∀ᵐ u : UnitSphere ∂μ.toSphere, P ((r.1 : ℝ) • (u : Space)) :=
    ae_ae_of_ae_prod hswap
  have hr' := (ae_withDensity_iff (μ := (volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
    (measurable_subtype_coe.pow_const d).ennreal_ofReal).mp hr
  apply (ae_restrict_iff' measurableSet_Ioi).mp
  apply (ae_restrict_iff_subtype measurableSet_Ioi).mpr
  filter_upwards [hr'] with r hr'
  exact (hr' (ENNReal.ofReal_pos.mpr (pow_pos r.2 d)).ne').filter_mono (Measure.ae_smul_measure_le _)

/-- The length of the sum of two independent uniform unit vectors has a
Lebesgue-absolutely-continuous distribution. The inverse change from length
to height is the polynomial $r^2/2-1$. -/
theorem quasiMeasurePreserving_sum_norm :
    QuasiMeasurePreserving (fun p : UnitSphere × UnitSphere => ‖(p.1 : Space) + (p.2 : Space)‖)
      (surface.prod surface) volume := by
  have hm : Measurable (fun p : UnitSphere × UnitSphere => ‖(p.1 : Space) + (p.2 : Space)‖) := by fun_prop
  refine ⟨hm, AbsolutelyContinuous.mk fun S hS hS0 => ?_⟩
  rw [Measure.map_apply hm hS, measure_eq_zero_iff_ae_notMem]
  apply (ae_prod_iff_ae_ae ((hS.preimage hm).compl)).mpr
  apply Filter.Eventually.of_forall
  intro u
  let f (r : ℝ) := r^2/2 - 1
  have hz : volume (f '' S) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (show Differentiable ℝ f by dsimp [f]; fun_prop).differentiableOn hS0
  have hh : ∀ᵐ t ∂heightLaw, t ∉ f '' S :=
    (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hz)).filter_mono (Measure.ae_smul_measure_le _)
  have hi : MeasurePreserving (fun v : UnitSphere => inner ℝ (u : Space) (v : Space)) surface heightLaw := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_inner_directionLaw (v := (u : Space)) (by simp), directionLaw,
      Measure.map_map (by fun_prop) measurable_subtype_coe]
    rfl
  filter_upwards [hi.quasiMeasurePreserving.ae hh] with v hv
  intro hmem
  apply hv
  refine ⟨_, hmem, ?_⟩
  dsimp [f]
  rw [norm_add_sq_real]
  simp
  ring

/-- The sum of two independent uniform sphere directions avoids every
Lebesgue-null subset of three-space. -/
theorem quasiMeasurePreserving_sphere_sum :
    QuasiMeasurePreserving (fun p : UnitSphere × UnitSphere => (p.1 : Space) + (p.2 : Space))
      (surface.prod surface) volume := by
  let add (p : UnitSphere × UnitSphere) := (p.1 : Space) + (p.2 : Space)
  have hm : Measurable add := by dsimp [add]; fun_prop
  refine ⟨hm, AbsolutelyContinuous.mk fun S hS hS0 => ?_⟩
  have hr := ae_radial_sections (measure_eq_zero_iff_ae_notMem.mp hS0)
  have hrad := quasiMeasurePreserving_sum_norm.ae hr
  have hn := quasiMeasurePreserving_sum_norm.ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := (volume : Measure ℝ)) 0))
  let rot (U : FrameGroup) := Prod.map (rotate U) (rotate U)
  have hrot (U) : MeasurePreserving (rot U) (surface.prod surface) (surface.prod surface) :=
    (measurePreserving_rotate U).prod (measurePreserving_rotate U)
  have htyp : ∀ᵐ p ∂surface.prod surface, ∀ᵐ U ∂frameLaw, add (rot U p) ∉ S := by
    filter_upwards [hrad, hn] with p hp hn
    have hz : 0 < ‖add p‖ := lt_of_le_of_ne (norm_nonneg _)
      (Ne.symm (show ‖add p‖ ≠ 0 from hn))
    let u : UnitSphere := ⟨‖add p‖⁻¹ • add p, by simp [norm_smul, hz.ne']⟩
    have hu : ‖add p‖ • (u : Space) = add p := by simp [u, smul_smul, hz.ne']
    filter_upwards [(measurePreserving_orbit u).quasiMeasurePreserving.ae (hp hz)] with U hU
    convert hU using 1
    change (U : Space →L[ℝ] Space) (p.1 : Space) + (U : Space →L[ℝ] Space) (p.2 : Space) ∈ S ↔ _
    rw [← map_add]
    change (U : Space →L[ℝ] Space) (add p) ∈ S ↔ ‖add p‖ • (U : Space →L[ℝ] Space) (u : Space) ∈ S
    rw [← map_smul, hu]
  have hmeas : Measurable (fun q : (UnitSphere × UnitSphere) × FrameGroup => add (rot q.2 q.1)) := by
    apply hm.comp
    exact (continuous_rotate.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (continuous_rotate.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  obtain ⟨U,hU⟩ := ((ae_ae_comm ((hS.preimage hmeas).compl)).mp htyp).exists
  rw [Measure.map_apply hm hS, measure_eq_zero_iff_ae_notMem]
  have hmap := (ae_map_iff (hrot U).measurable.aemeasurable (hS.preimage hm).compl).mpr hU
  simpa only [(hrot U).map_eq] using hmap

end Lemmata.ThreeSpaceNine
