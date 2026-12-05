module

public import Lemmata.ThreeSpaceNine.AngularTraceSpace
public import Lemmata.ThreeSpaceNine.RainbowCircles
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- Each color can be chosen inside the essential support of its own restriction. -/
theorem exists_supported_palette {k : ℕ} (C : SpherePalette k) :
    ∃ B : SpherePalette k, (∀ i, B.carrier i ⊆ C.carrier i) ∧
      ∀ i, B.carrier i ⊆ (surface.restrict (B.carrier i)).support := by
  let A (i) := C.carrier i ∩ (surface.restrict (C.carrier i)).support
  have he (i) : A i =ᵐ[surface] C.carrier i := by
    have H := Measure.measure_compl_support (μ := surface.restrict (C.carrier i))
    rw [Measure.restrict_apply Measure.isClosed_support.isOpen_compl.measurableSet] at H
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp H] with u hu
    exact propext ⟨fun h => h.1,fun h => ⟨h,by by_contra hn; exact hu ⟨hn,h⟩⟩⟩
  let B : SpherePalette k := {
    carrier := A
    measurable := fun i => (C.measurable i).inter Measure.isClosed_support.measurableSet
    disjoint := fun i j h => (C.disjoint h).mono inter_subset_left inter_subset_left
    cover := by
      filter_upwards [C.cover,ae_all_iff.mpr he] with u ⟨i,hi⟩ hu
      exact ⟨i,(hu i).symm ▸ hi⟩
    independent := fun i u hu v hv => C.independent i u hu.1 v hv.1 }
  refine ⟨B,fun _ => inter_subset_left,fun i u hu => ?_⟩
  change u ∈ (surface.restrict (A i)).support
  rw [Measure.restrict_congr_set (he i)]
  exact hu.2

theorem NoRainbowCircle.mono {k : ℕ} {A B : Fin k → Set UnitSphere}
    (no : NoRainbowCircle A) (h : ∀ i, B i ⊆ A i) : NoRainbowCircle B :=
  fun b hb V t hB => no b hb V t fun i => h i (hB i)

theorem ae_admissible_height {k : ℕ} (C : SpherePalette k) (V : FrameGroup) :
    ∀ᵐ b ∂heightLaw, AdmissibleCircle C V b :=
  ae_ae_of_ae_prod (p := fun q : ℝ × AngularCircle => ∃ i, rotate V (sphereLatitude q) ∈ C.carrier i)
    (((measurePreserving_rotate V).comp sphereLatitude_law).quasiMeasurePreserving.ae C.cover)

private theorem positive_height_interval {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1) :
    0 < heightLaw (Ioo a b) := by
  have hs : Ioo a b ⊆ Ioc (-1:ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1,hx.2.le.trans hb⟩
  rw [heightLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hs,Real.volume_Ioo]
  exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

/-- A trace along a fixed axis whose approximating circles all approach from one side. -/
def OneSidedTrace {k : ℕ} (C : SpherePalette k) (V : FrameGroup) (above : Bool)
    (T : AngularTrace k) : Prop :=
  ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (1/2)) ∧ (∀ n, if above then 1/2 < b n else b n < 1/2) ∧
    (∀ n, AdmissibleCircle C V (b n)) ∧ ∀ i, WeakLimit (fun n => circleVector C V (b n) i) (T.mass i)

theorem OneSidedTrace.isTrace {k : ℕ} {C : SpherePalette k} {V : FrameGroup} {s : Bool}
    {T : AngularTrace k} (h : OneSidedTrace C V s T) : IsAngularTraceAt C V T := by
  obtain ⟨b,hb,_,hc,hw⟩ := h
  exact ⟨fun _ => V,b,tendsto_const_nhds,hb,hc,hw⟩

theorem exists_oneSidedTrace {k : ℕ} (C : SpherePalette k) (V : FrameGroup) (s : Bool) :
    ∃ T : AngularTrace k, OneSidedTrace C V s T := by
  let r (n : ℕ) := (1/4:ℝ)*(1/((n:ℝ)+1))
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hsmall (n) : r n ≤ 1/4 := mul_le_of_le_one_right (by norm_num)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h0 : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (a := (1/4:ℝ)) tendsto_one_div_add_atTop_nhds_zero_nat
  have H (n : ℕ) : ∃ b, dist b (1/2:ℝ) < r n ∧ (if s then 1/2 < b else b < 1/2) ∧ AdmissibleCircle C V b := by
    let a : ℝ := if s then 1/2 else 1/2-r n
    let b : ℝ := if s then 1/2+r n else 1/2
    have hi : 0 < heightLaw (Ioo a b) := by
      apply positive_height_interval <;> cases s <;> simp only [a,b,Bool.false_eq_true,ite_false,ite_true] <;> linarith [hr n,hsmall n]
    obtain ⟨t,ht,hg⟩ := exists_mem_of_measure_ne_zero_of_ae hi.ne' (ae_restrict_of_ae (ae_admissible_height C V))
    refine ⟨t,?_,?_,hg⟩ <;> cases s <;> simp only [a,b,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] at ht ⊢
    all_goals first | linarith [hr n] | rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hr n]
  choose b hd hs hg using H
  have hb := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg (x := b n) (y := 1/2)) (fun n => (hd n).le) h0)
  obtain ⟨T,φ,hφ,hw⟩ := exists_angular_trace C (U := fun _ => V) hg
  exact ⟨T,b ∘ φ,hb.comp hφ.tendsto_atTop,fun n => hs _,fun n => hg _,hw⟩

/-- A label eventually missing at each longitude of a measurable set has zero weak mass there. -/
theorem circle_weak_zero_on {k : ℕ} {C : SpherePalette k} {T : AngularTrace k}
    {U : ℕ → FrameGroup} {b : ℕ → ℝ} {i : Fin k}
    (hw : WeakLimit (fun n => circleVector C (U n) (b n) i) (T.mass i))
    {S : Set AngularCircle} (hm : MeasurableSet S)
    (hz : ∀ᵐ t ∂angleLaw, t ∈ S → ∀ᶠ n in atTop, rotate (U n) (sphereLatitude (b n,t)) ∉ C.carrier i) :
    ∀ᵐ t ∂angleLaw, t ∈ S → T.mass i t = 0 := by
  have H := hw.ae_mul_zero (g := fun _ => oneL2 angleLaw) (c := oneL2 angleLaw)
    (fun n => (circleVector_range C (U n) (b n) i).mono fun t ht => by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2)
    ((T.range i).mono fun _ h => h.1) tendsto_const_nhds hm (by
      filter_upwards [hz,ae_all_iff.mpr (fun n => circleVector_ae C (U n) (b n) i)] with t ht he hS
      filter_upwards [ht hS] with n hn
      simp [he n,chartClass,hn])
  filter_upwards [H,oneL2_ae angleLaw] with t ht he hS
  simpa only [he,mul_one] using ht hS

end Lemmata.ThreeSpaceNine
