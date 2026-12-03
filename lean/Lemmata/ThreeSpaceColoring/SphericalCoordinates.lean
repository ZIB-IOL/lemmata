module

public import Lemmata.ThreeSpaceColoring.AxialRotation
public import Lemmata.ThreeSpaceColoring.SphericalHeight

/-! # The surface law in height and longitude coordinates -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal

/-- Probability Haar measure on longitude. -/
@[expose] noncomputable def angleLaw : Measure AngularCircle := addHaarMeasure ⊤

instance : IsProbabilityMeasure angleLaw := ⟨addHaarMeasure_self (K₀ := ⊤)⟩
instance : IsAddHaarMeasure angleLaw := by unfold angleLaw; infer_instance

theorem angleLaw_ac_volume : angleLaw ≪ volume := by
  change angleLaw ≪ ENNReal.ofReal (2*π) • addHaarMeasure ⊤
  exact Measure.absolutelyContinuous_smul (by positivity)

theorem volume_ac_angleLaw : (volume : Measure AngularCircle) ≪ angleLaw :=
  Measure.smul_absolutelyContinuous

/-- Height in the standard frame has uniform law on the interval. -/
theorem measurePreserving_height :
    MeasurePreserving (fun x : UnitSphere => (x : Space) 2) surface heightLaw := by
  refine ⟨by fun_prop, ?_⟩
  have H := map_inner_directionLaw (v := (northPole : Space)) (by simp)
  rw [directionLaw, Measure.map_map (by fun_prop) measurable_subtype_coe] at H
  convert H using 2
  funext x
  simp [northPole, EuclideanSpace.inner_single_left]

theorem measurable_axial_action : Measurable (fun p : UnitSphere × AngularCircle =>
    rotate (axialFrame p.2) p.1) := by
  apply Measurable.subtype_mk
  change Measurable (fun p : UnitSphere × AngularCircle => axialMap p.2 (p.1 : Space))
  exact continuous_axialMap.measurable.comp (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))

/-- Independently sampled height and longitude give the normalized two-sphere law. -/
theorem latitude_law :
    MeasurePreserving (Function.uncurry latitude) (heightLaw.prod angleLaw) directionLaw := by
  let L (p : UnitSphere × AngularCircle) := ((p.1 : Space) 2, longitude p.1 + p.2)
  have hL : MeasurePreserving L (surface.prod angleLaw) (heightLaw.prod angleLaw) :=
    measurePreserving_height.skew_product ((measurable_longitude.comp measurable_fst).add measurable_snd)
      (.of_forall fun x => (measurePreserving_add_left angleLaw (longitude x)).map_eq)
  let R (p : UnitSphere × AngularCircle) := rotate (axialFrame p.2) p.1
  have hswap : MeasurePreserving (fun p : AngularCircle × UnitSphere => (p.1, R (p.2,p.1)))
      (angleLaw.prod surface) (angleLaw.prod surface) :=
    (MeasurePreserving.id angleLaw).skew_product (g := fun t x => R (x,t)) (measurable_axial_action.comp measurable_swap)
      (.of_forall fun t => (measurePreserving_rotate (axialFrame t)).map_eq)
  have hR : MeasurePreserving R (surface.prod angleLaw) surface :=
    (measurePreserving_snd (μ := angleLaw) (ν := surface)).comp (hswap.comp (measurePreserving_swap ..))
  have he : Function.uncurry latitude ∘ L = (Subtype.val : UnitSphere → Space) ∘ R := by
    funext p
    exact (axial_eq_latitude _ _).symm
  refine ⟨continuous_latitude.measurable, ?_⟩
  rw [← hL.map_eq, Measure.map_map continuous_latitude.measurable hL.measurable, he,
    ← Measure.map_map measurable_subtype_coe hR.measurable, hR.map_eq]
  rfl

end Lemmata.ThreeSpaceColoring
