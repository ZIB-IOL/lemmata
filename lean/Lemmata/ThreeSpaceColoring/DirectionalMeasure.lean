module

public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Rotation invariance of the unit-vector law

Adapted from OpenAI, `OAI.Analysis.Fourier.Radial`, Apache-2.0.
The sphere results here use normalized surface measure in dimension three. -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal Pointwise

noncomputable section

/-- The probability law of a random unit vector in the ambient space. -/
@[expose] def directionLaw : Measure Space := surface.map Subtype.val

instance : IsProbabilityMeasure directionLaw := ⟨by simp [directionLaw]⟩

theorem ae_directionLaw_norm : ∀ᵐ ω ∂directionLaw, ‖ω‖ = 1 := by
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω => by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property

theorem sphereMeasure_apply_cone {s : Set Space} (hs : MeasurableSet s) :
    directionLaw s = ((volume : Measure Space).toSphere univ)⁻¹ * (3 *
      volume (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space) 1))) := by
  have he : (Subtype.val : sphere (0 : Space) 1 → Space) ''
      ((Subtype.val : sphere (0 : Space) 1 → Space) ⁻¹' s) =
      s ∩ sphere (0 : Space) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  rw [directionLaw, Measure.map_apply measurable_subtype_coe hs,
    surface, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe), he]
  simp [Space]

theorem volume_preimage_orthogonal (e : Space ≃ₗᵢ[ℝ] Space)
    (s : Set Space) : volume (e ⁻¹' s) = volume s := by
  calc
    _ = (Measure.map e volume) s := (e.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := congrArg (fun μ : Measure Space => μ s) e.measurePreserving.map_eq

theorem orthogonal_preimage_cone (e : Space ≃ₗᵢ[ℝ] Space)
    (s : Set Space) :
    Ioo (0 : ℝ) 1 • ((e ⁻¹' s) ∩ sphere (0 : Space) 1) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space) 1)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, e y, ⟨hy.1, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right, e.norm_map] using hy.2
    · simp only [map_smul]
  · rintro ⟨r, hr, y, hy, he⟩
    refine ⟨r, hr, e.symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, e.apply_symm_apply] using hy.1
    · simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using hy.2
    · apply e.injective
      simpa only [map_smul, e.apply_symm_apply] using he

theorem measurePreserving_sphere_orthogonal
    (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving e directionLaw directionLaw := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    sphereMeasure_apply_cone (hs.preimage e.continuous.measurable),
    orthogonal_preimage_cone, volume_preimage_orthogonal, sphereMeasure_apply_cone hs]

@[expose] def sphereCosineKernel (x : Space) : ℝ :=
  ∫ ω, Real.cos (inner ℝ x ω) ∂directionLaw

@[expose] def axisSphereCosineKernel (v : Space) (r : ℝ) : ℝ :=
  sphereCosineKernel (r • v)

theorem sphereCosineKernel_orthogonal
    (e : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    sphereCosineKernel (e x) = sphereCosineKernel x := by
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.cos (inner ℝ (e x) ω))
  simpa only [sphereCosineKernel, e.inner_map_map] using H.symm

theorem sphereCosineKernel_eq_of_norm_eq {x y : Space}
    (h : ‖x‖ = ‖y‖) : sphereCosineKernel x = sphereCosineKernel y := by
  let e : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  rw [← he]
  exact (sphereCosineKernel_orthogonal e x).symm

theorem sphereCosineKernel_radial {v : Space} (hv : ‖v‖ = 1)
    (x : Space) : sphereCosineKernel x = axisSphereCosineKernel v ‖x‖ := by
  apply sphereCosineKernel_eq_of_norm_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hv, mul_one]

end

end Lemmata.ThreeSpaceColoring
