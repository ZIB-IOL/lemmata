module

public import Lemmata.ThreeSpaceNine.ZonalMean
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Lemmata.ThreeSpaceNine.LatitudeOperator

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal RealInnerProductSpace

noncomputable abbrev sphereToL2 := ContinuousMap.toLp (E := ℝ) 2 surface ℝ

private theorem orbit_continuous_inner (a b : UnitSphere) (f g : C(UnitSphere,ℝ)) :
    ⟪orbitL2 a (sphereToL2 f),orbitL2 b (sphereToL2 g)⟫ = correlation f g a b := by
  rw [orbitL2_inner]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_orbit a).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) surface f),
    (measurePreserving_orbit b).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) surface g)] with U hu hv
  exact congrArg₂ (·*·) hu hv

/-- A pointwise formula for the means of a continuous function identifies
the Hilbert-space latitude operator. -/
theorem latitudeOperator_eq_of_mean (b : ℝ) (g F : C(UnitSphere,ℝ))
    (hF : ∀ U : FrameGroup, (∫ t, g (rotate U (sphereLatitude (b,t))) ∂angleLaw) =
      F (rotate U northPole)) : latitudeOperator b (sphereToL2 g) = sphereToL2 F := by
  apply ext_inner_left ℝ
  intro w
  refine (ContinuousMap.toLp_denseRange ℝ surface ℝ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).induction_on w
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro f
  rw [inner_latitudeOperator,orbit_continuous_inner,
    ← (orbitL2 northPole).inner_map_map (sphereToL2 f) (sphereToL2 F),orbit_continuous_inner]
  let v (t : AngularCircle) := sphereLatitude (b,t)
  have hc : Continuous v := continuous_sphereLatitude.comp (continuous_const.prodMk continuous_id)
  let Z (U : FrameGroup) (t : AngularCircle) := f (rotate U northPole) * g (rotate U (v t))
  have hZ : Continuous (Function.uncurry Z) :=
    (f.continuous.comp (continuous_rotate.comp (continuous_fst.prodMk continuous_const))).mul
      (g.continuous.comp (continuous_rotate.comp (continuous_fst.prodMk (hc.comp continuous_snd))))
  have hi : Integrable (Function.uncurry Z) (frameLaw.prod angleLaw) :=
    hZ.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have he (t : AngularCircle) : rotate (axialFrame t) (v 0) = v t := by
    apply Subtype.ext
    change axialMap t (latitude _ 0) = latitude _ t
    rw [axial_latitude,zero_add]
  have hrot (t : AngularCircle) : (∫ U, Z U t ∂frameLaw) = correlation f g northPole (v 0) := by
    have H := correlation_rotate f g (axialFrame t) northPole (v 0)
    rwa [axial_north,he] at H
  calc
    _ = ∫ t : AngularCircle, ∫ U, Z U t ∂frameLaw ∂angleLaw := by simp [hrot,v]
    _ = ∫ U, ∫ t, Z U t ∂angleLaw ∂frameLaw := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun U => ?_
      dsimp only [Z,v]
      rw [integral_const_mul,hF]

/-- A polynomial of a directional coordinate, as a continuous sphere function. -/
noncomputable def zonalFunction (q : UnitSphere) (P : Polynomial ℝ) : C(UnitSphere,ℝ) :=
  ⟨fun u => P.eval ⟪(q:Space),(u:Space)⟫,
    P.continuous.comp (continuous_const.inner continuous_subtype_val)⟩

theorem latitudeOperator_zonal_power (q : UnitSphere) {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (l : ℕ) :
    latitudeOperator b (sphereToL2 (zonalFunction q (Polynomial.X^l))) =
      sphereToL2 (zonalFunction q (zonalPolynomial b l)) := by
  apply latitudeOperator_eq_of_mean
  intro U
  simpa [zonalFunction] using zonalMean_eq_eval q U hb l

end Lemmata.ThreeSpaceNine
