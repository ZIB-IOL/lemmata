module

public import Lemmata.ThreeSpaceColoring.DirectionalMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The uniform orthogonal frame and its spherical marginals -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped ENNReal

/-- The orthogonal group of three-space, equipped with its operator-norm topology. -/
noncomputable abbrev FrameGroup := unitary (Space →L[ℝ] Space)

private instance : ContinuousStar (Space →L[ℝ] Space) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

instance : CompactSpace FrameGroup := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Space →L[ℝ] Space) 1).of_isClosed_subset isClosed_unitary
  intro U hU
  rw [mem_closedBall, dist_zero_right]
  apply U.opNorm_le_bound zero_le_one
  intro x
  simpa only [one_mul] using (Unitary.norm_map (⟨U, hU⟩ : FrameGroup) x).le

noncomputable instance : MeasurableSpace FrameGroup := borel FrameGroup
instance : BorelSpace FrameGroup := ⟨rfl⟩

instance : IsTopologicalGroup FrameGroup where
  continuous_mul := continuous_mul
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val

/-- Haar probability on the orthogonal group, invariant on both sides. -/
@[expose] noncomputable def frameLaw : Measure FrameGroup := haarMeasure ⊤

instance : IsHaarMeasure frameLaw := by unfold frameLaw; infer_instance
instance : IsProbabilityMeasure frameLaw := ⟨haarMeasure_self (K₀ := ⊤)⟩

instance : frameLaw.IsMulRightInvariant := by
  constructor
  intro V
  have : IsProbabilityMeasure (frameLaw.map (· * V)) := Measure.isProbabilityMeasure_map_iff
    (measurable_id.mul measurable_const).aemeasurable |>.mpr inferInstance
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The action of an orthogonal frame on a direction. -/
@[expose] def rotate (U : FrameGroup) (u : UnitSphere) : UnitSphere :=
  ⟨(U : Space →L[ℝ] Space) (u : Space), by
    simp [Unitary.norm_map]⟩

theorem rotate_mul (U V : FrameGroup) (u : UnitSphere) :
    rotate (U*V) u = rotate U (rotate V u) := rfl

theorem continuous_rotate : Continuous (Function.uncurry rotate) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)

theorem exists_rotate (x y : UnitSphere) : ∃ U : FrameGroup, rotate U x = y := by
  let e : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ ((x : Space)-(y : Space)))ᗮ.reflection
  use Unitary.linearIsometryEquiv.symm e
  apply Subtype.ext
  exact Submodule.reflection_sub (by simp : ‖(x : Space)‖ = ‖(y : Space)‖)

/-- The normalized spherical measure is invariant under every frame. -/
theorem measurePreserving_rotate (U : FrameGroup) : MeasurePreserving (rotate U) surface surface := by
  have hm : Continuous (rotate U) := continuous_rotate.comp (continuous_const.prodMk continuous_id)
  refine ⟨hm.measurable, ?_⟩
  apply (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe hm.measurable]
  have h := (measurePreserving_sphere_orthogonal (Unitary.linearIsometryEquiv U)).map_eq
  rw [directionLaw, Measure.map_map (Unitary.linearIsometryEquiv U).continuous.measurable measurable_subtype_coe] at h
  exact h

/-- The orbit of any given direction under Haar probability has exactly the
normalized surface law. This uses transitivity and both Haar invariances. -/
theorem frame_orbit_law (x : UnitSphere) : Measure.map (fun U => rotate U x) frameLaw = surface := by
  have hc (z : UnitSphere) : Continuous (fun U => rotate U z) :=
    continuous_rotate.comp (continuous_id.prodMk continuous_const)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (hc x).measurable hA]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  let f (z : UnitSphere) (U : FrameGroup) := A.indicator (fun _ => (1 : ℝ)) (rotate U z)
  have he (z : UnitSphere) :
      ∫ U, f z U ∂frameLaw = frameLaw.real ((fun U => rotate U x) ⁻¹' A) := by
    obtain ⟨V,rfl⟩ := exists_rotate x z
    have H := (measurePreserving_mul_right frameLaw V).integral_comp
      (MeasurableEquiv.mulRight V).measurableEmbedding (f x)
    have hpre : f x = ((fun U => rotate U x) ⁻¹' A).indicator (fun _ => (1 : ℝ)) := rfl
    calc
      _ = ∫ U, f x U ∂frameLaw := H
      _ = _ := by rw [hpre, show (fun _ : FrameGroup => (1 : ℝ)) = 1 from rfl, integral_indicator_one (hA.preimage (hc x).measurable)]
  have he' (U : FrameGroup) : ∫ z, f z U ∂surface = surface.real A := by
    have hp := measurePreserving_rotate U
    change (∫ z, ((rotate U) ⁻¹' A).indicator (fun _ => (1 : ℝ)) z ∂surface) = _
    rw [show (fun _ : UnitSphere => (1 : ℝ)) = 1 from rfl, integral_indicator_one (hA.preimage hp.measurable)]
    exact congrArg ENNReal.toReal (hp.measure_preimage hA.nullMeasurableSet)
  have hi : Integrable (Function.uncurry f) (surface.prod frameLaw) := by
    apply Integrable.of_bound ((measurable_const.indicator hA).comp
      (continuous_rotate.comp continuous_swap).measurable).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    change ‖A.indicator (fun _ => (1 : ℝ)) (rotate p.2 p.1)‖ ≤ 1
    classical
    by_cases h : rotate p.2 p.1 ∈ A <;> simp [h]
  change frameLaw.real _ = surface.real _
  simpa only [he, he', integral_const, probReal_univ, one_smul] using integral_integral_swap hi

end Lemmata.ThreeSpaceColoring
