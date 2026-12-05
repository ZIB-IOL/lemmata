module

public import Lemmata.ThreeSpaceNine.FrameSelection
public import Lemmata.ThreeSpaceNine.ProjectedLines
public import Lemmata.ThreeSpaceNine.StereoMeasure

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- A common subsequence of finitely many strongly convergent indicators
eventually preserves every label present at the limit, almost everywhere. -/
theorem stable_membership_subseq {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {U : ι → ℕ → RealL2 μ} {V : ι → RealL2 μ}
    {B : ι → ℕ → Set X} {A : ι → Set X}
    (hc : ∀ i, Tendsto (U i) atTop (𝓝 (V i)))
    (hb : ∀ i n, (U i n : X → ℝ) =ᵐ[μ] (B i n).indicator (fun _ => 1))
    (ha : ∀ i, (V i : X → ℝ) =ᵐ[μ] (A i).indicator (fun _ => 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∀ᵐ u ∂μ, u ∈ A i → ∀ᶠ n in atTop, u ∈ B i (φ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨φ,hφ,H⟩ := ih
    obtain ⟨ψ,hψ,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp ((hc i).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ,hφ.comp hψ,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      filter_upwards [hconv,ha i,ae_all_iff.mpr (fun n => hb i (φ (ψ n)))] with u hlim hbase hseq hu
      have hpos : 0 < V i u := by rw [hbase,indicator_of_mem hu]; norm_num
      filter_upwards [hlim.eventually (Ioi_mem_nhds hpos)] with n hn
      by_contra ht
      change u ∉ B i (φ (ψ n)) at ht
      change 0 < U i (φ (ψ n)) u at hn
      rw [hseq n,indicator_of_notMem ht] at hn
      exact lt_irrefl _ hn
    · exact (H j hj).mono fun u hu hi => hψ.tendsto_atTop.eventually (hu hi)

private theorem stable_labels_subseq {k : ℕ} (C : SpherePalette k) {U : ℕ → FrameGroup} {V : FrameGroup}
    (hU : Tendsto U atTop (𝓝 V)) (s : Finset (Fin k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∀ᵐ u ∂surface, rotate V u ∈ C.carrier i →
      ∀ᶠ n in atTop, rotate (U (φ n)) u ∈ C.carrier i := by
  let rot (W : FrameGroup) : C(UnitSphere,UnitSphere) :=
    ⟨rotate W,continuous_rotate.comp (continuous_const.prodMk continuous_id)⟩
  have hr : Continuous rot := ContinuousMap.continuous_of_continuous_uncurry rot continuous_rotate
  let F (i : Fin k) (W : FrameGroup) := Lp.compMeasurePreserving (rot W) (measurePreserving_rotate W) (C.vector i)
  have hc (i) : Tendsto (fun n => F i (U n)) atTop (𝓝 (F i V)) :=
    (tendsto_const_nhds (x := C.vector i)).compMeasurePreservingLp (hr.continuousAt.tendsto.comp hU)
      (fun n => measurePreserving_rotate (U n)) (measurePreserving_rotate V) (by norm_num)
  have he (i) (W : FrameGroup) : (F i W : UnitSphere → ℝ) =ᵐ[surface]
      ((rotate W) ⁻¹' C.carrier i).indicator (fun _ => 1) := by
    refine (Lp.coeFn_compMeasurePreserving _ _).trans (((measurePreserving_rotate W).quasiMeasurePreserving.ae_eq_comp (C.vector_ae i)).trans ?_)
    exact .of_forall fun u => by by_cases h : rotate W u ∈ C.carrier i <;> simp [h]
  exact stable_membership_subseq s hc (fun i n => he i (U n)) (fun i => he i V)

/-- A center in the essential support of the fifth class rules out four
distinct colors along any measurable random collinear configuration in its
stereographic plane, provided each endpoint has an absolutely continuous law. -/
theorem NoRainbowCircle.ae_line_exclusion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) (V : FrameGroup) (e : Equiv.Perm (Fin 5))
    (hp : rotate V northPole ∈ (surface.restrict (C.carrier (e 4))).support)
    {z : Fin 4 → X → ℂ} (hm : ∀ i, QuasiMeasurePreserving (z i) μ volume)
    (hl : ∀ᵐ x ∂μ, OnPlaneLine (fun i => z i x)) :
    ∀ᵐ x ∂μ, ¬ ∀ i, rotate V (fromPlane (z i x)) ∈ C.carrier (e i.castSucc) := by
  obtain ⟨U,hU,_,hu⟩ := select_frames_from_support (C.measurable _) V hp (Eventually.of_forall (fun _ => trivial))
  obtain ⟨φ,hφ,hc⟩ := stable_labels_subseq C hU Finset.univ
  have hs (i : Fin 4) := (quasiMeasurePreserving_fromPlane.comp (hm i)).ae (hc (e i.castSucc) (Finset.mem_univ _))
  filter_upwards [ae_all_iff.mpr hs,hl] with x hx hline paint
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => hx i (paint i)).exists
  exact no.line_exclusion (U (φ n)) e _ hline (hu (φ n)) hn

end Lemmata.ThreeSpaceNine
