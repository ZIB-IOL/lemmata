module

public import Lemmata.ThreeSpaceNine.AngularExclusion
public import Lemmata.ThreeSpaceNine.AngularCompatibility

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

private theorem longitude_first_neighbor : longitude (neighborCircle 0) = 0 := by
  change (((⟨sqrt (1-(1/2:ℝ)^2)*Angle.cos 0,sqrt (1-(1/2:ℝ)^2)*Angle.sin 0⟩ : ℂ).arg : ℝ) : AngularCircle) = 0
  simp only [Angle.cos_zero,Angle.sin_zero,mul_one,mul_zero,← Complex.ofReal_def,
    Complex.arg_ofReal_of_nonneg (sqrt_nonneg _),AddCircle.coe_zero]

/-- At almost every two-step walk, a positive trace at the intermediate
longitude excludes that color at the endpoint. -/
theorem IsAngularTraceAt.walk_exclusion {k : ℕ} {C : SpherePalette k} {V : FrameGroup}
    {T : AngularTrace k} (hT : IsAngularTraceAt C V T) (i : Fin k) :
    ∀ᵐ p ∂angleLaw.prod angleLaw, rotate V (twoStep p) ∈ C.carrier i → T.mass i p.2 = 0 := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n) : 0 < e n := by dsimp [e]; positivity
  let Good (s : ℝ) (a : AngularCircle) := ∀ n sign, RegularHeights (e n) 0 ((s,1/2),a) →
    fanPoint (he n) sign V (1/2) (s,a) ∈ C.carrier i → T.mass i a = 0
  have hall : ∀ᵐ s ∂heightLaw, ∀ᵐ a ∂angleLaw, Good s a :=
    ae_ae_of_ae_prod (p := fun p : ℝ × AngularCircle => Good p.1 p.2)
      (ae_all_iff.mpr fun n => ae_all_iff.mpr fun sign => hT.fan_exclusion i (he n) sign)
  have hM : MeasurableSet {p : AngularCircle × AngularCircle | rotate V (twoStep p) ∈ C.carrier i →
      T.mass i p.2 = 0} := by
    have H := ((C.measurable i).preimage ((measurePreserving_rotate V).measurable.comp measurable_twoStep)).compl.union
      (measurableSet_eq_fun (((Lp.stronglyMeasurable (T.mass i)).measurable).comp
        (measurable_snd (α := AngularCircle))) (measurable_const (a := (0:ℝ))))
    exact H.congr (by ext; simp only [mem_union,mem_compl_iff,mem_preimage,mem_ofPred_eq,Function.comp_apply]; tauto)
  apply (ae_prod_iff_ae_ae hM).mpr
  let v := neighborCircle 0
  have hv : (v : Space) 2 = 1/2 := rfl
  have hv' : (v : Space) 2 ∈ Ioo (-1:ℝ) 1 := by rw [hv]; constructor <;> norm_num
  have hh : QuasiMeasurePreserving twoStepHeight angleLaw heightLaw :=
    ⟨(continuous_const.add (continuous_const.mul Angle.continuous_cos) : Continuous twoStepHeight).measurable,twoStepHeight_ac⟩
  filter_upwards [hh.ae hall,hh.ae heightLaw_interior,hh.ae (ae_nontangent ((v:Space) 2))]
    with t ht ht' hne
  let u := rotate chordFlip (neighborCircle t)
  have hu : (u : Space) 2 = twoStepHeight t := chordFlip_height t
  have hd : dist u v = 1 := by
    change dist (rotate chordFlip _) (neighborCircle 0) = 1
    rw [← chordFlip_north,dist_rotate,dist_comm,dist_north_neighbor]
  obtain ⟨n,hreg⟩ := regular_of_nontangent u v hd (hu ▸ ht') hv' (hu ▸ hne)
  filter_upwards [ht] with a ha hmem
  obtain ⟨sign,hbranch⟩ := realize_chart (he n) u v hd a (hreg _)
  have hz := ha n sign
  apply hz (by simpa only [← hu,← hv] using hreg a)
  have heq := (hbranch V).1
  change chartLeft (he n) sign V 0 ((twoStepHeight t,1/2),a) ∈ C.carrier i
  rw [hu,hv,show longitude v = 0 from longitude_first_neighbor,zero_add] at heq
  rw [heq]
  exact hmem

/-- All labels positive in at least one of a specified family of angular traces. -/
noncomputable def angularPalette {k : ℕ} {ι : Type*} (T : ι → AngularTrace k) (t : AngularCircle) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => ∃ j, 0 < (T j).mass i t

@[simp] theorem mem_angularPalette {k : ℕ} {ι : Type*} (T : ι → AngularTrace k) (a : AngularCircle) (i : Fin k) :
    i ∈ angularPalette T a ↔ ∃ j, 0 < (T j).mass i a := by
  classical
  simp [angularPalette]

/-- Almost every longitude has at most two active labels across a countable
family of traces of a five-class partition. Three active labels would leave
only two independent colors on a whole unit-neighbor circle. -/
theorem angularPalette_card_le_two {ι : Type*} [Countable ι] {C : SpherePalette 5}
    {V : FrameGroup} {T : ι → AngularTrace 5} (ht : ∀ j, IsAngularTraceAt C V (T j)) :
    ∀ᵐ a ∂angleLaw, (angularPalette T a).card ≤ 2 := by
  classical
  have hz : ∀ᵐ p ∂angleLaw.prod angleLaw, ∀ i ∈ angularPalette T p.2, rotate V (twoStep p) ∉ C.carrier i := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr ((ht j).walk_exclusion)] with p hp i hi he
    obtain ⟨j,hj⟩ := (mem_angularPalette ..).mp hi
    exact hj.ne' (hp j i he)
  have hc := ((measurePreserving_rotate V).quasiMeasurePreserving.comp quasiMeasurePreserving_twoStep).ae C.cover
  filter_upwards [ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hz),
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hc)] with a hza hca
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (angularPalette T a).card by omega)
  let r := Finset.univ \ s
  have hr : r.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hcard]; decide
  let e : Fin 2 ≃ ↥r := Fintype.equivOfCardEq (by simpa using hr.symm)
  let W := V * axialFrame a * chordFlip
  let B (l : Fin 2) := (fun t => rotate W (neighborCircle t)) ⁻¹' C.carrier (e l).val
  have hm (l) : MeasurableSet (B l) :=
    (C.measurable _).preimage ((measurePreserving_rotate W).measurable.comp measurable_neighborCircle)
  have cover : ∀ᵐ t ∂angleLaw, t ∈ B 0 ∨ t ∈ B 1 := by
    filter_upwards [hza,hca] with t he hc
    obtain ⟨i,hi⟩ := hc
    have hir : i ∈ r := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun his => he i (hs his) hi⟩
    let l := e.symm ⟨i,hir⟩
    have hl : t ∈ B l := by
      change rotate W (neighborCircle t) ∈ C.carrier (e (e.symm ⟨i,hir⟩)).val
      rwa [e.apply_symm_apply]
    have hcases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide
    rcases hcases l with h₀ | h₁
    · exact Or.inl (h₀ ▸ hl)
    · exact Or.inr (h₁ ▸ hl)
  obtain ⟨t,hm₁ | hm₂⟩ := neighbor_circle_monochromatic (hm 0).nullMeasurableSet (volume_ac_angleLaw.ae_le cover)
  all_goals
    apply C.independent _ _ (by first | exact hm₁.1 | exact hm₂.1) _ (by first | exact hm₁.2 | exact hm₂.2)
    exact (dist_rotate ..).trans (dist_neighbor_step t)

theorem measurable_angularPalette {k : ℕ} {ι : Type*} [Countable ι] (T : ι → AngularTrace k) :
    Measurable (angularPalette T) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_angularPalette]
  apply measurableSet_setOfPred.mp
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable

theorem angularPalette_disjoint_shift {k : ℕ} {ι : Type*} [Countable ι] {C : SpherePalette k}
    {V : FrameGroup} {T : ι → AngularTrace k} (ht : ∀ j, IsAngularTraceAt C V (T j)) :
    ∀ᵐ t ∂angleLaw, Disjoint (angularPalette T t) (angularPalette T (t+(neighborAngle:AngularCircle))) := by
  filter_upwards [ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun y => ae_all_iff.mpr
    (fun i => (ht y).cross_compatible (ht x) (C.independent i) cos_neighborAngle)))] with t h
  apply Finset.disjoint_left.mpr
  intro i h1 h2
  obtain ⟨x,hx⟩ := (mem_angularPalette ..).mp h1
  obtain ⟨y,hy⟩ := (mem_angularPalette ..).mp h2
  exact (mul_pos hx hy).ne' (h x y i)

theorem AngularTrace.positive_outside {k : ℕ} (T : AngularTrace k) {s : Finset (Fin k)}
    (hz : ∀ i ∈ s, T.mass i = 0) : ∀ᵐ t ∂angleLaw, ∃ i ∉ s, 0 < T.mass i t := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ T.mass,oneL2_ae angleLaw,
    Lp.coeFn_zero ℝ 2 angleLaw,ae_all_iff.mpr T.range] with t hs h1 h0 hr
  rw [T.total,h1] at hs
  by_contra! h
  have he (i) : T.mass i t = 0 := by
    by_cases hi : i ∈ s
    · simpa only [hz i hi,Pi.zero_apply] using h0
    · exact le_antisymm (h i hi) (hr i).1
  simp [he] at hs

end Lemmata.ThreeSpaceNine
