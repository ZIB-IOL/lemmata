module

public import Lemmata.ThreeSpaceNine.ChordCharts
public import Lemmata.ThreeSpaceColoring.WeakEdge
public import Lemmata.ThreeSpaceNine.ZonalPolynomial

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped RealInnerProductSpace Topology

/-- Evaluation along the orbit of a fixed point is isometric in mean square. -/
noncomputable def orbitL2 (u : UnitSphere) : RealL2 surface →ₗᵢ[ℝ] RealL2 frameLaw :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_orbit u)

/-- Averaging over a latitude, defined by its bilinear form on the Haar law
of point pairs. This also defines it on equivalence classes of functions. -/
noncomputable def latitudeOperator (b : ℝ) : RealL2 surface →L[ℝ] RealL2 surface :=
  (orbitL2 northPole).toContinuousLinearMap.adjoint.comp
    (orbitL2 (sphereLatitude (b,0))).toContinuousLinearMap

theorem inner_latitudeOperator (b : ℝ) (f g : RealL2 surface) :
    ⟪f, latitudeOperator b g⟫ = ⟪orbitL2 northPole f, orbitL2 (sphereLatitude (b,0)) g⟫ := by
  exact (orbitL2 northPole).toContinuousLinearMap.adjoint_inner_right ..

theorem orbitL2_inner (a b : UnitSphere) (f g : RealL2 surface) :
    ⟪orbitL2 a f, orbitL2 b g⟫ = correlation f g a b := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_orbit a),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_orbit b)] with U h₁ h₂
  change inner ℝ (Lp.compMeasurePreserving _ _ f U) (Lp.compMeasurePreserving _ _ g U) = _
  rw [h₁,h₂,Real.inner_apply]
  rfl

theorem correlation_swap_points (a b : UnitSphere) (f g : UnitSphere → ℝ) :
    correlation f g a b = correlation g f a b := by
  let V : FrameGroup := Unitary.linearIsometryEquiv.symm ((ℝ ∙ ((a:Space)-(b:Space)))ᗮ.reflection)
  have he : rotate V a = b := Subtype.ext (Submodule.reflection_sub (by simp))
  have he' : rotate V b = a := by
    rw [← he]
    exact Subtype.ext (Submodule.reflection_reflection _ _)
  have H := correlation_rotate f g V a b
  rw [he,he'] at H
  simpa only [correlation,mul_comm] using H.symm

theorem latitudeOperator_symmetric (b : ℝ) (f g : RealL2 surface) :
    ⟪f, latitudeOperator b g⟫ = ⟪latitudeOperator b f,g⟫ := by
  calc
    _ = correlation f g northPole (sphereLatitude (b,0)) := (inner_latitudeOperator ..).trans (orbitL2_inner ..)
    _ = correlation g f northPole (sphereLatitude (b,0)) := correlation_swap_points ..
    _ = ⟪g, latitudeOperator b f⟫ := ((inner_latitudeOperator ..).trans (orbitL2_inner ..)).symm
    _ = _ := real_inner_comm ..

/-- The expected squared increment on a chord is determined by the latitude
operator at the chord's polar height. -/
theorem orbit_increment_sq (b : ℝ) (f : RealL2 surface) :
    ‖orbitL2 northPole f - orbitL2 (sphereLatitude (b,0)) f‖^2 =
      2 * (‖f‖^2 - ⟪f,latitudeOperator b f⟫) := by
  rw [norm_sub_sq_real,inner_latitudeOperator,LinearIsometry.norm_map,LinearIsometry.norm_map]
  ring

end Lemmata.ThreeSpaceNine
