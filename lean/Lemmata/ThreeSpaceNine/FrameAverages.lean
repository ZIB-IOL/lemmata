module

public import Lemmata.ThreeSpaceNine.DegreeSpaces
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal RealInnerProductSpace Topology

theorem continuous_orbitL2 (f : RealL2 surface) : Continuous (fun u => orbitL2 u f) := by
  let orbit (u : UnitSphere) : C(FrameGroup,UnitSphere) :=
    ⟨fun U => rotate U u,continuous_rotate.comp (continuous_id.prodMk continuous_const)⟩
  have ho : Continuous orbit := ContinuousMap.continuous_of_continuous_uncurry orbit
    (continuous_rotate.comp continuous_swap)
  exact (continuous_const (y := f)).compMeasurePreservingLp ho (fun u => measurePreserving_orbit u) (by norm_num)

private theorem orbit_latitude_integrable (b : ℝ) (f : RealL2 surface) :
    Integrable (fun t => orbitL2 (sphereLatitude (b,t)) f) angleLaw :=
  (((continuous_orbitL2 f).comp (continuous_sphereLatitude.comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)

/-- Averaging the orbit pullbacks in the frame-space Hilbert norm. -/
noncomputable def latitudeFrameAverage (b : ℝ) : RealL2 surface →L[ℝ] RealL2 frameLaw :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, orbitL2 (sphereLatitude (b,t)) f ∂angleLaw
      map_add' := fun f g => by simp only [map_add,integral_add (orbit_latitude_integrable b f) (orbit_latitude_integrable b g)]
      map_smul' := fun c f => by simp [integral_smul] } 1 (by
        intro f
        simpa only [LinearMap.coe_mk,AddHom.coe_mk,LinearIsometry.norm_map,integral_const,
          probReal_univ,one_smul,one_mul] using
          norm_integral_le_integral_norm (μ := angleLaw) (fun t => orbitL2 (sphereLatitude (b,t)) f))

/-- For a bounded measurable representative the Hilbert-space mean agrees
almost everywhere with the ordinary arclength integral in the chosen frame. -/
theorem latitudeFrameAverage_rep (b : ℝ) (f : RealL2 surface) {g : UnitSphere → ℝ}
    (hg : Measurable g) {K : ℝ} (hK : ∀ x, ‖g x‖ ≤ K) (hfg : (f : UnitSphere → ℝ) =ᵐ[surface] g) :
    (latitudeFrameAverage b f : FrameGroup → ℝ) =ᵐ[frameLaw]
      fun U => ∫ t, g (rotate U (sphereLatitude (b,t))) ∂angleLaw := by
  let Z (U : FrameGroup) (t : AngularCircle) := g (rotate U (sphereLatitude (b,t)))
  have hm : Measurable (Function.uncurry Z) := hg.comp (continuous_rotate.measurable.comp
    (measurable_fst.prodMk (continuous_sphereLatitude.measurable.comp (measurable_const.prodMk measurable_snd))))
  have hi (μ : Measure FrameGroup) [IsFiniteMeasure μ] : Integrable (Function.uncurry Z) (μ.prod angleLaw) :=
    Integrable.of_bound hm.aestronglyMeasurable K (.of_forall fun _ => hK _)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable (by norm_num)) (hi frameLaw).integral_prod_left
  intro S hS hμ
  let w : RealL2 frameLaw := indicatorConstLp 2 hS hμ.ne 1
  rw [← L2.inner_indicatorConstLp_one hS hμ.ne]
  change ⟪w,∫ t, orbitL2 (sphereLatitude (b,t)) f ∂angleLaw⟫ = ∫ U in S, ∫ t, Z U t ∂angleLaw ∂frameLaw
  rw [← integral_inner (orbit_latitude_integrable b f),integral_integral_swap (hi (frameLaw.restrict S))]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only [w]
  rw [L2.inner_indicatorConstLp_one]
  let a := sphereLatitude (b,t)
  exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_compMeasurePreserving f (measurePreserving_orbit a)).trans
    ((measurePreserving_orbit a).quasiMeasurePreserving.ae_eq_comp hfg)))

/-- Pulling the spherical latitude operator back by the frame's pole gives
the arclength average in that same frame. -/
theorem orbit_latitudeOperator {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (f : RealL2 surface) :
    orbitL2 northPole (latitudeOperator b f) = latitudeFrameAverage b f := by
  let T := (orbitL2 northPole).toContinuousLinearMap.comp (latitudeOperator b) - latitudeFrameAverage b
  let W := T.ker
  have hw : IsClosed (W : Set (RealL2 surface)) := T.isClosed_ker
  have hs (n : ℕ) : degreeSpace n ≤ W := by
    apply Submodule.topologicalClosure_minimal _ _ hw
    apply Submodule.span_le.mpr
    rintro _ ⟨q,j,_,rfl⟩
    change orbitL2 northPole (latitudeOperator b (spherePower q j)) - latitudeFrameAverage b (spherePower q j) = 0
    apply sub_eq_zero.mpr
    rw [latitudeOperator_zonal_power q hb]
    apply Lp.ext
    let A := zonalFunction q (Polynomial.X^j)
    let B := zonalFunction q (zonalPolynomial b j)
    have hB := ((Lp.coeFn_compMeasurePreserving (sphereToL2 B) (measurePreserving_orbit northPole)).trans
      ((measurePreserving_orbit northPole).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp surface B)))
    have hA := latitudeFrameAverage_rep b (sphereToL2 A) A.continuous.measurable (K := ‖A‖)
      (fun x => A.norm_coe_le_norm x) (ContinuousMap.coeFn_toLp surface A)
    filter_upwards [hA,hB] with U hu hv
    apply hv.trans
    rw [hu]
    symm
    simpa [A,B,zonalFunction] using zonalMean_eq_eval q U hb j
  have H := hw.closure_subset (closure_mono (iUnion_subset fun n => hs n) (degreeSpace_dense f))
  exact sub_eq_zero.mp H

/-- The polar-height-one-half operator computes the actual fraction of a
Borel color class on almost every frame's unit neighbor circle. -/
theorem neighborMass_rep {A : Set UnitSphere} (hA : MeasurableSet A) :
    let f : RealL2 surface := indicatorConstLp 2 hA (measure_ne_top _ _) 1
    ∀ᵐ U ∂frameLaw, latitudeOperator (1/2) f (rotate U northPole) =
      angleLaw.real ((fun t => rotate U (neighborCircle t)) ⁻¹' A) := by
  intro f
  have hm := latitudeFrameAverage_rep (1/2) f (measurable_const.indicator hA) (K := 1)
    (fun x => by by_cases h : x ∈ A <;> simp [h]) (indicatorConstLp_coeFn (c := (1:ℝ)))
  rw [← orbit_latitudeOperator (by norm_num : (1/2:ℝ) ∈ Icc (-1:ℝ) 1)] at hm
  have he (t : AngularCircle) : sphereLatitude ((1/2:ℝ),t) = neighborCircle t := by
    apply Subtype.ext; change latitude _ _ = latitude _ _; norm_num
  filter_upwards [hm,Lp.coeFn_compMeasurePreserving (latitudeOperator (1/2) f)
    (measurePreserving_orbit northPole)] with U h hU
  change orbitL2 northPole (latitudeOperator (1/2) f) U = _ at hU
  simp only [Function.comp_apply] at hU
  rw [← hU,h]
  simp_rw [he]
  let T := (fun t => rotate U (neighborCircle t)) ⁻¹' A
  have hT : MeasurableSet T := hA.preimage ((measurePreserving_rotate U).measurable.comp measurable_neighborCircle)
  calc
    _ = ∫ t, T.indicator 1 t ∂angleLaw := by
      apply integral_congr_ae
      refine .of_forall fun t => ?_
      by_cases ht : rotate U (neighborCircle t) ∈ A <;> simp [T,ht]
    _ = _ := integral_indicator_one hT

end Lemmata.ThreeSpaceNine
