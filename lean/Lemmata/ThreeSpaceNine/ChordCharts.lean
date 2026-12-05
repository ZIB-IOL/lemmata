module

public import Lemmata.ThreeSpaceNine.ShiftedChords
public import Lemmata.ThreeSpaceNine.WeakMotion

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal Topology

/-- The clamped height gives a globally continuous spherical parameterization
with the same law as the ordinary latitude on the interval of valid heights. -/
noncomputable def sphereLatitude (p : ℝ × AngularCircle) : UnitSphere :=
  ⟨latitude (max (-1) (min 1 p.1)) p.2,
    latitude_mem ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩ _⟩

theorem continuous_sphereLatitude : Continuous sphereLatitude :=
  (continuous_latitude.comp ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
    continuous_snd)).subtype_mk _

theorem sphereLatitude_law : MeasurePreserving sphereLatitude (heightLaw.prod angleLaw) surface := by
  refine ⟨continuous_sphereLatitude.measurable, ?_⟩
  apply (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe continuous_sphereLatitude.measurable]
  change _ = directionLaw
  rw [← latitude_law.map_eq]
  apply Measure.map_congr
  have hh : ∀ᵐ h ∂heightLaw, h ∈ Ioc (-1 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [(measurePreserving_fst (μ := heightLaw) (ν := angleLaw)).quasiMeasurePreserving.ae hh]
    with p hp
  change latitude (max (-1) (min 1 p.1)) p.2 = latitude p.1 p.2
  rw [min_eq_right hp.2,max_eq_right hp.1.le]

abbrev ChordParameters := (ℝ × ℝ) × AngularCircle

noncomputable def chordLaw : Measure ChordParameters := (heightLaw.prod heightLaw).prod angleLaw

instance : IsProbabilityMeasure chordLaw := by unfold chordLaw; infer_instance

/-- The first endpoint before the longitude displacement. -/
noncomputable def leftEndpoint (p : ChordParameters) : UnitSphere := sphereLatitude (p.1.1,p.2)

/-- The second endpoint, at the other height and the original longitude. -/
noncomputable def rightEndpoint (p : ChordParameters) : UnitSphere := sphereLatitude (p.1.2,p.2)

theorem leftEndpoint_law : MeasurePreserving leftEndpoint chordLaw surface :=
  sphereLatitude_law.comp ((measurePreserving_fst (μ := heightLaw) (ν := heightLaw)).prod
    (MeasurePreserving.id angleLaw))

theorem rightEndpoint_law : MeasurePreserving rightEndpoint chordLaw surface :=
  sphereLatitude_law.comp ((measurePreserving_snd (μ := heightLaw) (ν := heightLaw)).prod
    (MeasurePreserving.id angleLaw))

/-- Adding a height-dependent longitude preserves the parameter law. -/
noncomputable def longitudeShift (f : C(ℝ × ℝ, AngularCircle)) : ChordParameters ≃ₜ ChordParameters where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (f.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (f.continuous.comp continuous_fst))

theorem longitudeShift_law (f : C(ℝ × ℝ, AngularCircle)) :
    MeasurePreserving (longitudeShift f) chordLaw chordLaw :=
  (MeasurePreserving.id (heightLaw.prod heightLaw)).skew_product
    (g := fun h a => a + f h) (measurable_snd.add (f.continuous.measurable.comp measurable_fst))
    (.of_forall fun h => (measurePreserving_add_right angleLaw (f h)).map_eq)

theorem continuous_chordShift {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => chordShift ε p.1 p.2.1 p.2.2) := by
  apply (AddCircle.continuous_mk' (2*π)).comp
  apply Real.continuous_arccos.comp
  unfold latitudeRadius
  apply Continuous.div₀ (by fun_prop) (by fun_prop)
  exact fun _ => ne_of_gt (hε.trans_le (le_max_left ..))

/-- The two longitude branches of the translated unit-chord equation. -/
noncomputable def branchAngle (ε : ℝ) (positive : Bool) (d : ℝ) (h : ℝ × ℝ) : AngularCircle :=
  if positive then chordShift ε d h.1 h.2 else -chordShift ε d h.1 h.2

theorem continuous_branchAngle {ε : ℝ} (hε : 0 < ε) (positive : Bool) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => branchAngle ε positive p.1 p.2) := by
  cases positive
  · exact (continuous_chordShift hε).neg
  · exact continuous_chordShift hε

noncomputable def chordChange {ε : ℝ} (hε : 0 < ε) (positive : Bool) (d : ℝ) :
    ChordParameters ≃ₜ ChordParameters :=
  longitudeShift ⟨branchAngle ε positive d, by
    have H : Continuous (fun h : ℝ × ℝ => (d,h)) := continuous_const.prodMk continuous_id
    have hC := (continuous_branchAngle hε positive).comp H
    exact hC⟩

theorem chordChange_law {ε : ℝ} (hε : 0 < ε) (positive : Bool) (d : ℝ) :
    MeasurePreserving (chordChange hε positive d) chordLaw chordLaw := longitudeShift_law _

/-- Orthogonal motion of a sphere direction, as a measure-preserving homeomorphism. -/
noncomputable def frameHomeomorph (U : FrameGroup) : UnitSphere ≃ₜ UnitSphere where
  toFun := rotate U
  invFun := rotate U⁻¹
  left_inv u := by rw [← rotate_mul, inv_mul_cancel]; rfl
  right_inv u := by rw [← rotate_mul, mul_inv_cancel]; rfl
  continuous_toFun := continuous_rotate.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_rotate.comp (continuous_const.prodMk continuous_id)

theorem WeakLimit.rotate {f : ℕ → RealL2 surface} {b : RealL2 surface} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) {U : ℕ → FrameGroup} {V : FrameGroup}
    (hU : Filter.Tendsto U Filter.atTop (𝓝 V)) :
    WeakLimit (fun n => Lp.compMeasurePreserving _ (measurePreserving_rotate (U n)) (f n))
      (Lp.compMeasurePreserving _ (measurePreserving_rotate V) b) := by
  apply hw.pullback_moving hb (fun n => frameHomeomorph (U n)) (frameHomeomorph V)
    (fun n => measurePreserving_rotate (U n)) (measurePreserving_rotate V)
  let F (A : FrameGroup) : C(UnitSphere,UnitSphere) :=
    ⟨ThreeSpaceColoring.rotate A⁻¹, continuous_rotate.comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (continuous_rotate.comp (continuous_fst.inv.prodMk continuous_snd))
  exact (hc.tendsto V).comp hU

/-- Weak limits are stable under the moving longitude chart; the inverse
subtracts the same continuous shift from the angular variable. -/
theorem WeakLimit.shift_longitude {f : ℕ → RealL2 chordLaw} {b : RealL2 chordLaw} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (positive : Bool) {d : ℕ → ℝ} {D : ℝ}
    (hd : Filter.Tendsto d Filter.atTop (𝓝 D)) :
    WeakLimit (fun n => Lp.compMeasurePreserving _ (chordChange_law hε positive (d n)) (f n))
      (Lp.compMeasurePreserving _ (chordChange_law hε positive D) b) := by
  apply hw.pullback_moving hb (fun n => chordChange hε positive (d n)) (chordChange hε positive D) (fun n => chordChange_law hε positive (d n))
    (chordChange_law hε positive D)
  let F (a : ℝ) : C(ChordParameters,ChordParameters) :=
    ⟨(Lemmata.ThreeSpaceNine.chordChange hε positive a).symm,
      (Lemmata.ThreeSpaceNine.chordChange hε positive a).symm.continuous⟩
  have hc : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hpair : Continuous (fun p : ℝ × ChordParameters => (p.1,p.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hangle := (continuous_branchAngle hε positive).comp hpair
    have hsub := (show Continuous (fun p : ℝ × ChordParameters => p.2.2) from
      continuous_snd.comp continuous_snd).sub hangle
    have H := (show Continuous (fun p : ℝ × ChordParameters => p.2.1) from
      continuous_fst.comp continuous_snd).prodMk hsub
    exact H
  exact (hc.tendsto D).comp hd

/-- Polar height of the second endpoint of a chord of length `h`. -/
noncomputable def chordHeight (h : ℝ) : ℝ := 1-h^2/2

theorem chordHeight_mem {h : ℝ} (hh : h ∈ Icc 0 2) : chordHeight h ∈ Icc (-1:ℝ) 1 := by
  dsimp [chordHeight]
  constructor <;> nlinarith [sq_nonneg h, mul_nonneg (sub_nonneg.mpr hh.2) (show 0 ≤ 2+h by linarith [hh.1])]

theorem chordHeight_distance {h : ℝ} (hh : h ∈ Icc 0 2) :
    dist northPole (sphereLatitude (chordHeight h,0)) = h := by
  let v := sphereLatitude (chordHeight h,0)
  have he : (v : Space) 2 = chordHeight h := by
    change max (-1) (min 1 (chordHeight h)) = _
    rw [min_eq_right (chordHeight_mem hh).2,max_eq_right (chordHeight_mem hh).1]
  have H := norm_sub_sq_real (northPole : Space) (v : Space)
  rw [← dist_eq_norm,inner_north,he] at H
  simp only [norm_eq_of_mem_sphere northPole,norm_eq_of_mem_sphere v,chordHeight] at H
  change dist (northPole : Space) (v : Space) = h
  nlinarith [dist_nonneg (x := (northPole:Space)) (y := (v:Space)),hh.1]

end Lemmata.ThreeSpaceNine
