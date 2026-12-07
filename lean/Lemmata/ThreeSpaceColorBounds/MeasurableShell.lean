module

public import Lemmata.ThreeSpaceColorBounds.ShellMass

/-! # Thin open shells about the unit sphere need six measurable colors -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Shell
open Lemmata.ThreeSpaceColoring MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal Topology Classical
noncomputable section

/-- Five independent Borel sets cannot cover even almost all of any open shell
about the unit sphere. The five sets need not be disjoint. -/
theorem no_five_borel_shell {ε : ℝ} (hε : 0 < ε) (A : Fin 5 → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) :
    ¬ ∀ᵐ z ∂volume, |‖z‖-1| < ε → ∃ i, z ∈ A i := by
  intro cover
  let a := min (ε/16) (1/8)
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  have h₁ : a ≤ ε/16 := min_le_left ..
  have h₂ : a ≤ 1/8 := min_le_right ..
  let K := annulus a
  have hK : IsCompact K := compact_annulus a
  obtain ⟨η,hη,lower⟩ := shell_triple_mass hm hind hε (by linarith : 2*a < 1)
    (by linarith : 2*a ≤ ε/4) cover
  let τ := (1/20:ℝ)*η^2
  have hτ : 0<τ := by dsimp [τ]; positivity
  let M (i : Fin 5) (r : ℝ) (x : Space) := ballDensity (A i) r x * sphereAverage (A i) x ^ 2
  have nonneg (i r x) : 0 ≤ M i r x := mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)
  have finite : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have int (i) {r : ℝ} (hr : 0<r) : IntegrableOn (M i r) K := by
    apply Integrable.of_bound ((continuous_ballDensity (A i) hr).measurable.mul
      ((measurable_sphereAverage (hm i)).pow_const 2)).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro x
    change ‖M i r x‖ ≤ 1
    rw [Real.norm_of_nonneg (nonneg i r x)]
    exact (mul_le_mul_of_nonneg_right (ballDensity_le_one (A i) hr x) (sq_nonneg _)).trans
      (by simpa using pow_le_one₀ (sphereAverage_nonneg (A i) x) (sphereAverage_le_one (A i) x) (n:=2))
  have energy {r : ℝ} (hr : 0 < r) :
      τ * volume.real (K ∩ tripleRegion A r (1/20)) ≤ ∑ i, ∫ x in K, M i r x := by
    let e (x : Space) := ∑ i, M i r x
    have bound := mul_meas_ge_le_integral_of_nonneg (f := e)
      (.of_forall fun x => Finset.sum_nonneg fun i _ => nonneg i r x)
      (integrable_finsetSum _ (fun i _ => int i hr)) τ
    have sub : tripleRegion A r (1/20) ≤ᵐ[volume.restrict K] {x | τ ≤ e x} := by
      filter_upwards [lower] with x hx hx3
      let D := Finset.univ.filter (fun i => (1/20:ℝ)<ballDensity (A i) r x)
      obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ D.card from hx3)
      obtain ⟨i,hi,hiη⟩ := hx s hcard
      have hd := (Finset.mem_filter.mp (hs hi)).2.le
      have small : τ ≤ M i r x := mul_le_mul hd (pow_le_pow_left₀ hη.le hiη 2)
        (sq_nonneg _) (ballDensity_nonneg _ _ _)
      exact small.trans (Finset.single_le_sum (f := fun i => M i r x) (fun j _ => nonneg j r x) (Finset.mem_univ i))
    have meas := ENNReal.toReal_mono (measure_ne_top (volume.restrict K) _) (measure_mono_ae sub)
    change (volume.restrict K).real _ ≤ (volume.restrict K).real _ at meas
    rw [measureReal_restrict_apply' hK.measurableSet,inter_comm] at meas
    exact (mul_le_mul_of_nonneg_left meas hτ.le).trans (bound.trans_eq (integral_finsetSum _ (fun i _ => int i hr)))
  have small : (fun r => ∑ i, ∫ x in K, M i r x) =o[𝓝[>] (0:ℝ)] (fun r => r^2) :=
    IsLittleO.fun_sum fun i _ => single_set_moment (hm i) (hind i) hK
  let c := a*volume.real (ball (0:Space) 1)/140^3
  have cv : 0 < volume.real (ball (0:Space) 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr (by norm_num : (0:ℝ)<1))).ne' measure_ball_lt_top.ne
  have hc : 0<c := by dsimp [c]; positivity
  let scale (n : ℕ) := a/((n:ℝ)+1)
  have hscale : Tendsto scale atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [scale,div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a,
      .of_forall fun n => div_pos ha (by positivity)⟩
  have low := shell_triple_volume hm hind ha (by linarith : a<ε) (by linarith : a≤1) cover
  obtain ⟨n,hvol,hup⟩ := (low.and (hscale.eventually (small.bound (show 0<τ*c/2 by positivity)))).exists
  let r := scale n
  have hr : 0<r := div_pos ha (by positivity)
  change c*r^2 ≤ volume.real (K ∩ tripleRegion A r (1/20)) at hvol
  change ‖∑ i, ∫ x in K, M i r x‖ ≤ (τ*c/2)*‖r^2‖ at hup
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hup
  have bad := (mul_le_mul_of_nonneg_left hvol hτ.le).trans (energy hr)
  linarith [le_abs_self (∑ i, ∫ x in K, M i r x),mul_pos (mul_pos hτ hc) (sq_pos_of_pos hr),
    show ‖∑ i, ∫ x in K, M i r x‖ = |∑ i, ∫ x in K, M i r x| from Real.norm_eq_abs _]

/-- The exclusion holds for Lebesgue-measurable classes, with the shell about
any center and with coverage required only up to a set of volume zero. -/
theorem no_five_measurable_shell (p : Space) {ε : ℝ} (hε : 0 < ε) (A : Fin 5 → Set Space)
    (hm : ∀ i, NullMeasurableSet (A i) volume)
    (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) :
    ¬ ∀ᵐ z ∂volume, |dist z p-1| < ε → ∃ i, z ∈ A i := by
  intro cover
  choose B sub meas agree using fun i => (hm i).exists_measurable_subset_ae_eq
  let D (i : Fin 5) := (fun z : Space => p+z) ⁻¹' B i
  apply no_five_borel_shell hε D (fun i => (meas i).preimage (measurable_const.add measurable_id))
    (fun i x hx y hy d => hind i _ (sub i hx) _ (sub i hy) (by rwa [dist_add_left]))
  have H : ∀ᵐ z ∂volume, |dist z p-1| < ε → ∃ i, z ∈ B i := by
    filter_upwards [cover,ae_all_iff.mpr agree] with z hz ha hnear
    obtain ⟨i,hi⟩ := hz hnear
    exact ⟨i,(ha i).symm ▸ hi⟩
  simpa only [D,mem_preimage,dist_eq_norm,add_sub_cancel_left] using (eventually_add_left_iff volume p).mpr H

theorem thin_shell_in_open {p : Space} {U : Set Space} (ho : IsOpen U)
    (inc : sphere p 1 ⊆ U) : ∃ ε > (0:ℝ), ∀ z, |dist z p-1| < ε → z ∈ U := by
  obtain ⟨δ,hδ,sub⟩ := (isCompact_sphere p 1).exists_thickening_subset_open ho inc
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
  intro z hz
  let d := dist z p
  have hd : 0 < d := by linarith [(abs_lt.mp (hz.trans_le (min_le_right ..))).1]
  let v := d⁻¹ • (z-p)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖d⁻¹‖ * ‖z-p‖ from norm_smul ..,← dist_eq_norm,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have recover : d • v = z-p := by simp [v,smul_smul,hd.ne']
  have w : p+v ∈ sphere p 1 := by simpa [mem_sphere,dist_eq_norm] using hv
  apply sub
  apply mem_thickening_iff.mpr
  refine ⟨p+v,w,?_⟩
  calc
    dist z (p+v) = ‖(z-p)-v‖ := by rw [dist_eq_norm,sub_add_eq_sub_sub]
    _ = ‖(d-1) • v‖ := by rw [← recover,sub_smul,one_smul]
    _ = |d-1| := by rw [norm_smul,Real.norm_eq_abs,hv,mul_one]
    _ < δ := hz.trans_le (min_le_left ..)

/-- Every unit sphere meets the essential supports of at least six colors in
any finite independent Borel palette that covers almost all of three-space. -/
theorem six_supports_on_every_unit_sphere {k : ℕ} (C : ColorClasses k) (p : Space) :
    6 ≤ (Finset.univ.filter fun i => ((sphere p 1) ∩ (volume.restrict (C.carrier i)).support).Nonempty).card := by
  let F (i : Fin k) := (volume.restrict (C.carrier i)).support
  let t := Finset.univ.filter fun i => ((sphere p 1) ∩ F i).Nonempty
  change 6 ≤ t.card
  by_contra! h
  let U := (⋃ i ∈ (↑(Finset.univ \ t) : Set (Fin k)), F i)ᶜ
  have ho : IsOpen U := ((Finset.univ \ t).finite_toSet.isClosed_biUnion (fun _ _ =>
    MeasureTheory.Measure.isClosed_support)).isOpen_compl
  have inc : sphere p 1 ⊆ U := by
    intro x hx hh
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp hh
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hit⟩)
  obtain ⟨ε,hε,inside⟩ := thin_shell_in_open ho inc
  let e := Fintype.equivFin t
  let A (j : Fin 5) : Set Space :=
    if hj : j.val < Fintype.card t then C.carrier (e.symm ⟨j.val,hj⟩).val else ∅
  apply no_five_measurable_shell p hε A
  · intro j
    dsimp only [A]
    split
    · exact (C.measurable _).nullMeasurableSet
    · exact MeasurableSet.empty.nullMeasurableSet
  · intro j
    dsimp only [A]
    split
    · exact C.independent _
    · simp
  · have supp (i) : ∀ᵐ z ∂volume, z ∈ C.carrier i → z ∈ F i :=
      (ae_restrict_iff' (C.measurable i)).mp MeasureTheory.Measure.support_mem_ae
    filter_upwards [C.cover,eventually_all.mpr supp] with z hz hs hnear
    obtain ⟨i,hi⟩ := hz
    have ht : i ∈ t := by
      by_contra hn
      exact inside z hnear (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,hs i hi⟩)
    let b : t := ⟨i,ht⟩
    let j := e b
    have hcard : Fintype.card t = t.card := Fintype.card_coe _
    refine ⟨⟨j.val,by have := j.isLt; omega⟩,?_⟩
    change z ∈ (if hj : j.val < Fintype.card t then C.carrier (e.symm ⟨j.val,hj⟩).val else ∅)
    rw [dite_eq_left j.isLt]
    simpa only [j,e.symm_apply_apply,b] using hi

end
end Lemmata.ThreeSpaceColorBounds.Shell
