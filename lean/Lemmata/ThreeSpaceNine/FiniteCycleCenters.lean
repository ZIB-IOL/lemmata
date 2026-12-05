module

public import Lemmata.ThreeSpaceNine.CycleGraphs
public import Lemmata.ThreeSpaceNine.SphericalPencils
public import Lemmata.ThreeSpaceNine.FivePositive

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

private theorem remaining_square_label (e : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 4, e i.castSucc ∈ cycleLabels false) : e 4 = 4 := by
  obtain ⟨j,hj⟩ := e.surjective 4
  have H (a : Fin 5) : e a = 4 → a = 4 := Fin.lastCases (by simp) (fun i he => by
    have hh := h i
    rw [he] at hh
    exact (by decide : (4 : Fin 5) ∉ cycleLabels false) hh |>.elim) a
  exact H j hj ▸ hj

private theorem exists_projection_pole {C : SpherePalette 5} {p q : UnitSphere} {b : Bool}
    (hp : HasLabeledCycle C p b) (hq : HasLabeledCycle C q b) (hne : q ≠ p) :
    ∃ V : FrameGroup, p ≠ rotate V northPole ∧ ∀ e : Equiv.Perm (Fin 5),
      (∀ i : Fin 4, e i.castSucc ∈ cycleLabels b) →
      rotate V northPole ∈ (surface.restrict (C.carrier (e 4))).support := by
  cases b
  · have H : surface.restrict (C.carrier 4) ≠ 0 :=
      fun h => (five_spherical_classes_positive C 4).ne' (by simpa using congrArg (fun m : Measure UnitSphere => m univ) h)
    obtain ⟨s,hs⟩ := Measure.nonempty_support H
    obtain ⟨V,rfl⟩ := exists_rotate northPole s
    exact ⟨V,fun he => hp.outside (by decide : (4 : Fin 5) ∉ cycleLabels false) (he ▸ hs),
      fun e h => by simpa only [remaining_square_label e h] using hs⟩
  · obtain ⟨V,rfl⟩ := exists_rotate northPole q
    exact ⟨V,hne.symm,fun e _ => hq.support (show e 4 ∈ Finset.univ from Finset.mem_univ _)⟩

/-- A fixed labeled four- or five-cycle can persist at only finitely many
centers in a spherical five-class palette with no rainbow circle. -/
theorem finite_labeled_cycle_centers {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) (b : Bool) :
    {p | HasLabeledCycle C p b}.Finite := by
  classical
  by_contra hinf
  let S := {p | HasLabeledCycle C p b}
  obtain ⟨p,hacc⟩ := Set.Infinite.exists_accPt_principal (s := S) hinf
  have hcl := mem_closure_iff_nhdsWithin_neBot.mpr (accPt_principal_iff_nhdsWithin.mp hacc)
  obtain ⟨W,hW,hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hw (n) : HasLabeledCycle C (W n) b := (hW n).1
  have hne (n) : W n ≠ p := (hW n).2
  have hp : HasLabeledCycle C p b := (isClosed_hasLabeledCycle C b).mem_of_tendsto hlim (.of_forall hw)
  obtain ⟨V,hV,hpole⟩ := exists_projection_pole hp (hw 0) (hne 0)
  obtain ⟨c,L,hL,hcL,hE⟩ := accumulating_support_three_edges no hlim hne (cycleLabels_first_four b)
    (fun _ hi => hp.support hi) (fun n _ hi => (hw n).support hi)
    (fun _ hi => hp.outside hi) V hV hpole
  have hs : L ⊆ Finset.univ.filter fun j => {j,c} ∈ cycleEdges b := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp.adj_iff _ _).mp
      ⟨fun h => hcL (h ▸ hj),hE j hj⟩⟩
  have hd := (Finset.card_le_card hs).trans (cycle_degree_le_two b c)
  omega

theorem NoRainbowCircle.permute {C : SpherePalette 5} (no : NoRainbowCircle C.carrier)
    (e : Equiv.Perm (Fin 5)) : NoRainbowCircle (permuteSpherePalette C e).carrier := by
  intro b hb V t h
  apply no b hb V (t ∘ e.symm)
  intro j
  simpa only [permuteSpherePalette,e.apply_symm_apply,Function.comp_apply] using h (e.symm j)

/-- Finiteness holds simultaneously for all labelings of both cycles. -/
theorem finite_cycle_centers {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) :
    {p | ∃ (e : Equiv.Perm (Fin 5)) (b : Bool), HasLabeledCycle (permuteSpherePalette C e) p b}.Finite := by
  simp only [Set.ofPred_exists]
  exact Set.finite_iUnion fun e => Set.finite_iUnion fun b => finite_labeled_cycle_centers (no.permute e) b

end Lemmata.ThreeSpaceNine
