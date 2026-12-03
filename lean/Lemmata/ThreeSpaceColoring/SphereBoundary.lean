module

public import Lemmata.ThreeSpaceColoring.BoundaryNeighbors
public import Lemmata.ThreeSpaceColoring.PeriodicBalance

/-! # A mixed point on the standard latitude of a suitably oriented palette -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open scoped ENNReal

set_option maxHeartbeats 1000000 in
/-- A common frame brings a conull palette into an orientation in which its
standard neighbor circle is also covered up to a set of zero length. -/
theorem exists_good_orientation {k : ℕ} (C : SpherePalette k) :
    ∃ B : SpherePalette k, B.goodHeight (1/2) := by
  let P (U : FrameGroup) (t : AngularCircle) := ∃ i, rotate U (neighborCircle t) ∈ C.carrier i
  have hrot : Measurable (fun p : FrameGroup × AngularCircle => rotate p.1 (neighborCircle p.2)) :=
    continuous_rotate.measurable.comp (measurable_fst.prodMk (measurable_neighborCircle.comp measurable_snd))
  have hm : MeasurableSet {p : FrameGroup × AngularCircle | P p.1 p.2} := by
    simp only [P,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (C.measurable i).preimage hrot
  have ht (t : AngularCircle) : ∀ᵐ U ∂frameLaw, P U t :=
    (measurePreserving_orbit (neighborCircle t)).quasiMeasurePreserving.ae (p := fun x => ∃ i, x ∈ C.carrier i) C.cover
  obtain ⟨U,hU⟩ := ((ae_ae_comm (μ := frameLaw) (ν := angleLaw) hm).mpr (.of_forall ht)).exists
  let B : SpherePalette k := {
    carrier := fun i => rotate U ⁻¹' C.carrier i
    measurable := fun i => (C.measurable i).preimage (measurePreserving_rotate U).measurable
    disjoint := fun _ _ h => (C.disjoint h).preimage _
    cover := (measurePreserving_rotate U).quasiMeasurePreserving.ae C.cover
    independent := fun i x hx y hy h => C.independent i _ hx _ hy ((dist_rotate U x y).trans h) }
  exact ⟨B,hU.mono fun t ht => (B.mem_covered (neighborCircle t)).mpr ht⟩

private theorem angular_mass_mixed {k : ℕ} (C : SpherePalette k) (hg : C.goodHeight (1/2)) :
    ∃ i, let S := neighborCircle ⁻¹' C.carrier i
      0 < volume.real S ∧ volume.real S < 2*Real.pi := by
  classical
  let S (i : Fin k) := neighborCircle ⁻¹' C.carrier i
  have hm (i) : MeasurableSet (S i) := (C.measurable i).preimage measurable_neighborCircle
  have hfull : (⋃ i, S i) =ᵐ[volume] univ := by
    filter_upwards [volume_ac_angleLaw.ae_le hg] with t ht
    exact propext ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ((C.mem_covered (neighborCircle t)).mp ht)⟩
  have hT : volume.real (univ : Set AngularCircle) = 2*Real.pi := by
    rw [measureReal_def,AddCircle.measure_univ,ENNReal.toReal_ofReal (by positivity)]
  have he : ∃ i, 0 < volume.real (S i) := by
    by_contra! h
    have H (i) := le_antisymm (h i) measureReal_nonneg
    have hs := measureReal_iUnion_fintype (μ := volume) (f := S)
      (fun i j hij => (C.disjoint hij).preimage _) hm
    rw [measureReal_congr hfull,hT] at hs
    simp [H] at hs
  obtain ⟨i,hi⟩ := he
  refine ⟨i,hi,?_⟩
  let a : AngularCircle := neighborAngle
  let V := (·+a) ⁻¹' S i
  have hd : Disjoint (S i) V := disjoint_left.mpr fun t ht hv =>
    C.independent i _ ht _ hv (dist_neighbor_step t)
  have heq : volume.real V = volume.real (S i) := congrArg ENNReal.toReal (measure_preimage_add_right volume a (S i))
  have hs := measureReal_mono (μ := (volume : Measure AngularCircle)) (subset_univ (S i ∪ V))
  rw [measureReal_union hd ((hm i).preimage (measurable_id.add measurable_const)),heq,hT] at hs
  linarith [Real.pi_pos]

/-- At every mixed latitude, a maximum of a centered primitive gives a
point where no coordinate has density one. -/
theorem exists_mixed_on_neighbor_circle {k : ℕ} (C : SpherePalette k) (hg : C.goodHeight (1/2)) :
    ∃ x : UnitSphere, (x : Space) 2 = 1/2 ∧ ∀ j, x ∉ axialPure (C.carrier j) := by
  classical
  obtain ⟨i,hpos,hlt⟩ := angular_mass_mixed C hg
  let S := neighborCircle ⁻¹' C.carrier i
  have hS : MeasurableSet S := (C.measurable i).preimage measurable_neighborCircle
  let T := 2*Real.pi
  let m := volume.real S/T
  have hT : 0 < T := by dsimp [T]; positivity
  have hm0 : 0 < m := div_pos hpos hT
  have hm1 : m < 1 := (div_lt_one hT).mpr hlt
  let f (t : ℝ) := S.indicator (fun _ => (1:ℝ)) (t : AngularCircle)
  have hf : Measurable f := (measurable_const.indicator hS).comp AddCircle.measurable_mk'
  have hb (t) : f t ∈ Icc 0 1 := by by_cases h : (t : AngularCircle) ∈ S <;> simp [f,h]
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp [uIoc]⟩
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun t => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hb t).1] using (hb t).2)
  have hp : Function.Periodic f T := fun t => by simp only [f,T,AddCircle.coe_add_period]
  have hmean : (∫ t in 0..T, f t) = m*T := by
    have H := AddCircle.intervalIntegral_preimage (2*Real.pi) 0 (S.indicator (1 : AngularCircle → ℝ))
    change (∫ t in 0..T, S.indicator (1 : AngularCircle → ℝ) (t : AngularCircle)) = volume.real S/T*T
    rw [div_mul_cancel₀ _ hT.ne']
    simpa only [zero_add,integral_indicator_one hS,T] using H
  obtain ⟨t,ht⟩ := balanced_periodic_center hT hp hi hb hmean
  let x := neighborCircle (t : AngularCircle)
  have hx : (x : Space) 2 = 1/2 := rfl
  have hfrac (r : ℝ) (hr : 0 < r) : axialFraction (C.carrier i) r x =
      (∫ u in (t-r)..(t+r), f u)/(2*r) := by
    let B := closedBall t r
    let A := (fun u : ℝ => (u : AngularCircle)) ⁻¹' S
    have hA := hS.preimage (show Measurable ((↑) : ℝ → AngularCircle) from AddCircle.measurable_mk')
    have hturn (s : ℝ) : turn s (neighborCircle 0) = neighborCircle (s : AngularCircle) := by
      rw [turn,axial_neighbor,zero_add]
    rw [show x = turn t (neighborCircle 0) from (hturn t).symm,axialFraction_shift,
      Real.volume_real_closedBall hr.le]
    congr 1
    simp_rw [hturn]
    rw [intervalIntegral.integral_of_le (by linarith),setIntegral_congr_set Ioc_ae_eq_Icc]
    change volume.real (A ∩ closedBall t r) =
      ∫ u in Icc (t-r) (t+r), A.indicator (1 : ℝ → ℝ) u
    rw [integral_indicator_one hA,measureReal_restrict_apply hA,Real.closedBall_eq_Icc]
  refine ⟨x,hx,fun j hj => ?_⟩
  have hbound (n : ℕ) := ht (reciprocalRadius n) (reciprocalRadius_pos n)
  simp_rw [← hfrac _ (reciprocalRadius_pos _)] at hbound
  by_cases hji : j = i
  · subst j
    have H := le_of_tendsto' hj (fun n => (hbound n).2)
    linarith
  · have H (n : ℕ) : axialFraction (C.carrier j) (reciprocalRadius n) x ≤ 1-m/2 := by
      have hh : axialFraction (C.carrier j) (reciprocalRadius n) x +
          axialFraction (C.carrier i) (reciprocalRadius n) x ≤ 1 := by
        apply window_fraction_pair measurableSet_closedBall ((C.measurable i).preimage (measurable_turn_time x))
          measure_closedBall_lt_top.ne (ENNReal.toReal_pos (measure_closedBall_pos volume 0 (reciprocalRadius_pos n)).ne' measure_closedBall_lt_top.ne)
        exact .of_forall fun u h => disjoint_left.mp (C.disjoint hji) h.1 h.2
      linarith [(hbound n).1]
    have := le_of_tendsto' hj H
    linarith

/-- Four independent Borel classes cannot cover almost every direction. -/
theorem sphere_four_impossible : ¬ Nonempty (SpherePalette 4) := by
  rintro ⟨C⟩
  obtain ⟨B,hB⟩ := exists_good_orientation C
  obtain ⟨x,hx,hm⟩ := exists_mixed_on_neighbor_circle B hB
  exact impossible_mixed_point B x (by rw [hx]; norm_num) (hx ▸ hB) hm

end Lemmata.ThreeSpaceColoring
