module

public import Lemmata.ThreeSpaceColoring.AxialDensity
public import Lemmata.ThreeSpaceColoring.TiltedLatitude
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Latitudes on which the Borel cores cover almost every longitude -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open scoped ENNReal

/-- View the union of the Borel cores as a set in the ambient space. -/
@[expose] def SpherePalette.covered {k : ℕ} (C : SpherePalette k) : Set Space :=
  Subtype.val '' (⋃ i, C.carrier i)

theorem SpherePalette.measurableSet_covered {k : ℕ} (C : SpherePalette k) : MeasurableSet C.covered :=
  (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr
    (MeasurableSet.iUnion C.measurable)

theorem SpherePalette.mem_covered {k : ℕ} (C : SpherePalette k) (x : UnitSphere) :
    (x : Space) ∈ C.covered ↔ ∃ i, x ∈ C.carrier i := by
  change x ∈ Subtype.val ⁻¹' (Subtype.val '' (⋃ i, C.carrier i)) ↔ _
  rw [Subtype.val_injective.preimage_image,mem_iUnion]

/-- At a good height almost every longitude is colored. -/
@[expose] def SpherePalette.goodHeight {k : ℕ} (C : SpherePalette k) (z : ℝ) : Prop :=
  ∀ᵐ t ∂angleLaw, latitude z t ∈ C.covered

theorem SpherePalette.ae_goodHeight {k : ℕ} (C : SpherePalette k) : ∀ᵐ z ∂heightLaw, C.goodHeight z := by
  have hc : ∀ᵐ x ∂directionLaw, x ∈ C.covered :=
    (ae_map_iff measurable_subtype_coe.aemeasurable C.measurableSet_covered).mpr
      (C.cover.mono fun x h => (C.mem_covered x).mpr h)
  exact ae_ae_of_ae_prod (latitude_law.quasiMeasurePreserving.ae hc)

theorem height_le_one (x : UnitSphere) : |(x : Space) 2| ≤ 1 := by
  simpa only [Real.norm_eq_abs, norm_eq_of_mem_sphere x] using PiLp.norm_apply_le (x : Space) (2 : Fin 3)

theorem SpherePalette.neighbor_goodHeight {k : ℕ} (C : SpherePalette k) (U : FrameGroup)
    (hu : |(rotate U northPole : Space) 2| < 1) :
    ∀ᵐ t ∂angleLaw, let z := (rotate U (neighborCircle t) : Space) 2
      |z| < 1 ∧ C.goodHeight z := by
  have hh := C.ae_goodHeight
  rw [heightLaw,ae_ennreal_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0),ae_restrict_iff' measurableSet_Ioc] at hh
  have h := (quasiMeasurePreserving_neighbor_height U hu).ae ((hh.and (volume.ae_ne (-1))).and (volume.ae_ne 1))
  filter_upwards [h] with t ht
  let z := (rotate U (neighborCircle t) : Space) 2
  have hz : |z| ≤ 1 := height_le_one _
  have hz' : -1 < z ∧ z < 1 := ⟨lt_of_le_of_ne (abs_le.mp hz).1 ht.1.2.symm,
    lt_of_le_of_ne (abs_le.mp hz).2 ht.2⟩
  exact ⟨abs_lt.mpr hz',ht.1.1 ⟨hz'.1,hz'.2.le⟩⟩

/-- Full coverage of a latitude gives full coverage in every real parameter
window of radius at most one, regardless of starting longitude. -/
theorem SpherePalette.ae_cover_window {k : ℕ} (C : SpherePalette k) {x : UnitSphere}
    (hx : C.goodHeight ((x : Space) 2)) {r : ℝ} (hr : r ≤ 1) :
    ∀ᵐ t ∂volume.restrict (closedBall (0:ℝ) r), ∃ i, turn t x ∈ C.carrier i := by
  have ha := (measurePreserving_add_left angleLaw (longitude x)).quasiMeasurePreserving.ae
    (p := fun t => latitude ((x : Space) 2) t ∈ C.covered) hx
  have hvol := volume_ac_angleLaw.ae_le ha
  have H := (AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)).quasiMeasurePreserving.ae hvol
  have hs : closedBall (0:ℝ) r ⊆ Ioc (-Real.pi) (-Real.pi+2*Real.pi) := by
    rw [Real.closedBall_eq_Icc,zero_sub,zero_add]
    intro t ht
    exact ⟨by linarith [Real.pi_gt_three,ht.1],by linarith [Real.pi_gt_three,ht.2]⟩
  filter_upwards [H.filter_mono (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hs le_rfl)).ae_le] with t ht
  apply (C.mem_covered _).mp
  change (rotate (axialFrame (t : AngularCircle)) x : Space) ∈ _
  rw [axial_eq_latitude]
  exact ht

theorem SpherePalette.sum_axialFraction {k : ℕ} (C : SpherePalette k) {x : UnitSphere}
    (hx : C.goodHeight ((x : Space) 2)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∑ i, axialFraction (C.carrier i) r x = 1 := by
  classical
  let B := closedBall (0:ℝ) r
  let S (i : Fin k) := ((fun t => turn t x) ⁻¹' C.carrier i) ∩ B
  have heq : (⋃ i, S i) =ᵐ[volume] B := by
    have H := (ae_restrict_iff' measurableSet_closedBall).mp (C.ae_cover_window hx hr')
    filter_upwards [H] with t ht
    apply propext
    refine ⟨fun h => (mem_iUnion.mp h).elim fun _ h => h.2, fun h => ?_⟩
    obtain ⟨i,hi⟩ := ht h
    exact mem_iUnion.mpr ⟨i,hi,h⟩
  have hd : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    ((C.disjoint hij).preimage _).mono inter_subset_left inter_subset_left
  have hm (i) : MeasurableSet (S i) := ((C.measurable i).preimage
    (measurable_turn.comp (measurable_id.prodMk measurable_const))).inter measurableSet_closedBall
  have H := measureReal_iUnion_fintype (μ := volume) hd hm
    (fun _ => measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
  rw [measureReal_congr heq] at H
  have hB := ENNReal.toReal_pos (measure_closedBall_pos volume (0:ℝ) hr).ne' measure_closedBall_lt_top.ne
  simp only [axialFraction,← Finset.sum_div]
  exact (div_eq_one_iff_eq hB.ne').mpr H.symm

end Lemmata.ThreeSpaceColoring
