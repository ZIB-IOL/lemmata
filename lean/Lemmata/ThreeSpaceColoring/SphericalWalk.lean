module

public import Lemmata.ThreeSpaceColoring.TwoStepHeight

/-! # The absolutely continuous two-step spherical walk -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal

/-- Reflection exchanging the standard endpoints of a unit chord. -/
@[expose] noncomputable def chordFlip : FrameGroup :=
  Unitary.linearIsometryEquiv.symm
    ((ℝ ∙ ((northPole : Space)-(neighborCircle 0 : Space)))ᗮ.reflection)

theorem chordFlip_north : rotate chordFlip northPole = neighborCircle 0 := by
  apply Subtype.ext
  exact Submodule.reflection_sub (by simp)

theorem chordFlip_twice (x : UnitSphere) : rotate chordFlip (rotate chordFlip x) = x := by
  apply Subtype.ext
  exact Submodule.reflection_reflection _ _

theorem inner_north (x : Space) : inner ℝ (northPole : Space) x = x 2 := by
  simp [northPole, EuclideanSpace.inner_single_left]

theorem chordFlip_height (s : AngularCircle) :
    (rotate chordFlip (neighborCircle s) : Space) 2 = twoStepHeight s := by
  rw [← inner_north]
  have H := Unitary.inner_map_map chordFlip (northPole : Space) (rotate chordFlip (neighborCircle s) : Space)
  change inner ℝ (rotate chordFlip northPole : Space) (rotate chordFlip (rotate chordFlip (neighborCircle s)) : Space) =
    inner ℝ (northPole : Space) (rotate chordFlip (neighborCircle s) : Space) at H
  rw [← H, chordFlip_north, chordFlip_twice]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change ((sqrt (1-(1/2:ℝ)^2)*Angle.cos s)*(sqrt (1-(1/2:ℝ)^2)*Angle.cos 0)) +
    ((sqrt (1-(1/2:ℝ)^2)*Angle.sin s)*(sqrt (1-(1/2:ℝ)^2)*Angle.sin 0)) + (1/2)*(1/2) = _
  rw [Angle.cos_zero, Angle.sin_zero]
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 1-(1/2:ℝ)^2 by norm_num)
  dsimp [twoStepHeight]
  linear_combination Angle.cos s * hr

/-- First turn through $s$ at the intermediate vertex, then randomize the
longitude of the endpoint about the starting pole. -/
@[expose] noncomputable def twoStep (p : AngularCircle × AngularCircle) : UnitSphere :=
  rotate (axialFrame p.2) (rotate chordFlip (neighborCircle p.1))

theorem measurable_neighborCircle : Measurable neighborCircle :=
  (show Continuous neighborCircle from (continuous_latitude.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _).measurable

set_option maxHeartbeats 800000 in
theorem measurable_twoStep : Measurable twoStep := by
  have hm : Measurable (fun p : AngularCircle × AngularCircle => rotate chordFlip (neighborCircle p.1)) := (measurePreserving_rotate chordFlip).measurable.comp (measurable_neighborCircle.comp
    (measurable_fst (β := AngularCircle)))
  change Measurable ((fun p : UnitSphere × AngularCircle => rotate (axialFrame p.2) p.1) ∘
    fun p : AngularCircle × AngularCircle => (rotate chordFlip (neighborCircle p.1), p.2))
  exact measurable_axial_action.comp (hm.prodMk measurable_snd)

/-- Absolute continuity, sufficient for both the compactness argument and
finding a neighbor circle outside a spherical null set. -/
theorem quasiMeasurePreserving_twoStep :
    QuasiMeasurePreserving twoStep (angleLaw.prod angleLaw) surface := by
  let Y (s : AngularCircle) := rotate chordFlip (neighborCircle s)
  let H := angleLaw.map twoStepHeight
  let G (p : AngularCircle × AngularCircle) := (twoStepHeight p.1, longitude (Y p.1) + p.2)
  have hy : Measurable Y := (measurePreserving_rotate chordFlip).measurable.comp measurable_neighborCircle
  have hh : Measurable twoStepHeight := (continuous_const.add
    (continuous_const.mul Angle.continuous_cos) : Continuous twoStepHeight).measurable
  have hg : MeasurePreserving G (angleLaw.prod angleLaw) (H.prod angleLaw) :=
    (show MeasurePreserving twoStepHeight angleLaw H from ⟨hh,rfl⟩).skew_product
      (g := fun s t => longitude (Y s)+t)
      (((measurable_longitude.comp hy).comp measurable_fst).add measurable_snd)
      (.of_forall fun s => (measurePreserving_add_left angleLaw (longitude (Y s))).map_eq)
  have he : (Subtype.val : UnitSphere → Space) ∘ twoStep = Function.uncurry latitude ∘ G := by
    funext p
    exact (axial_eq_latitude _ _).trans (by rw [chordFlip_height]; rfl)
  let μ := angleLaw.prod angleLaw
  have hac : μ.map ((Subtype.val : UnitSphere → Space) ∘ twoStep) ≪ directionLaw := by
    rw [he, ← Measure.map_map continuous_latitude.measurable hg.measurable, hg.map_eq, ← latitude_law.map_eq]
    exact (twoStepHeight_ac.prod (Measure.AbsolutelyContinuous.refl (μ := angleLaw))).map continuous_latitude.measurable
  refine ⟨measurable_twoStep, Measure.AbsolutelyContinuous.mk (fun S hS hz => ?_)⟩
  let e := MeasurableEmbedding.subtype_coe (show MeasurableSet (sphere (0 : Space) 1) from isClosed_sphere.measurableSet)
  have hm := e.measurableSet_image.mpr hS
  have hz' : directionLaw ((Subtype.val : UnitSphere → Space) '' S) = 0 := by
    rw [directionLaw, Measure.map_apply measurable_subtype_coe hm, Subtype.val_injective.preimage_image]
    exact hz
  have H' := hac hz'
  rw [← Measure.map_map measurable_subtype_coe measurable_twoStep, Measure.map_apply measurable_subtype_coe hm,
    Subtype.val_injective.preimage_image] at H'
  exact H'

end Lemmata.ThreeSpaceColoring
