module

public import Lemmata.ThreeSpaceNine.FullStates
public import Lemmata.ThreeSpaceNine.OrientedArc
public import Lemmata.ThreeSpaceNine.ArcCoordinates

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- On an interval of a diagonal the two ends of each unit step have
opposite, locally full states when their lists overlap. -/
def SectorBlocks (D : AngularStates) (A : AngularAxis) (i : Bool) (a b : ℝ) (startsDiagonal : Bool) : Prop :=
  (∀ x ∈ Ioo a (b-neighborAngle), A.point x ∈ D.fullState (if startsDiagonal then diagonalState i else 2)) ∧
  (∀ x ∈ Ioo (a+neighborAngle) b, A.point x ∈ D.fullState (if startsDiagonal then 2 else diagonalState i))

theorem AngularStates.full_of_missing (D : AngularStates) (i : Bool) {t : AngularCircle}
    (ho : t ∉ D.support (diagonalState (!i))) (hx : t ∉ D.support 2) : t ∈ D.fullState (diagonalState i) := by
  intro j hj
  have H : ∀ (i : Bool) (j : Fin 3), j ≠ diagonalState i → j = diagonalState (!i) ∨ j = 2 := by decide
  rcases H i j hj with h | h <;> rw [h] <;> assumption

theorem AngularStates.fifth_of_missing (D : AngularStates) (i : Bool) {t : AngularCircle}
    (hd : t ∉ D.support (diagonalState i)) (ho : t ∉ D.support (diagonalState (!i))) : t ∈ D.fullState 2 := by
  intro j hj
  have H : ∀ (i : Bool) (j : Fin 3), j ≠ 2 → j = diagonalState i ∨ j = diagonalState (!i) := by decide
  rcases H i j hj with h | h <;> rw [h] <;> assumption

theorem AngularStates.next_excluded (D : AngularStates) (A : AngularAxis) (i : Fin 3) (x : ℝ)
    (h : A.point x ∈ D.fullState i) : A.point (x+neighborAngle) ∉ D.support i := by
  have eq := A.point_step x
  cases hr : A.reverse
  · simp only [hr,Bool.false_eq_true,ite_false] at eq
    rw [← eq]; exact D.fullState_excludes_next i _ h
  · simp only [hr,ite_true] at eq
    exact D.fullState_excludes_previous i _ (eq.symm ▸ h)

theorem AngularStates.previous_excluded (D : AngularStates) (A : AngularAxis) (i : Fin 3) (x : ℝ)
    (h : A.point (x+neighborAngle) ∈ D.fullState i) : A.point x ∉ D.support i := by
  have eq := A.point_step x
  cases hr : A.reverse
  · simp only [hr,Bool.false_eq_true,ite_false] at eq
    exact D.fullState_excludes_previous i _ (eq.symm ▸ h)
  · simp only [hr,ite_true] at eq
    rw [← eq]; exact D.fullState_excludes_next i _ h

private theorem fixed_end {P Q : Set ℝ} (hP : IsClosed P) (hQ : IsClosed Q) {O : Set ℝ}
    (ho : IsOpen O) (hc : IsPreconnected O) (h : ∀ x ∈ O, (x ∈ P ↔ x ∉ Q)) :
    (O ⊆ Pᶜ) ∨ (O ⊆ Qᶜ) := by
  have hin : O ⊆ (O ∩ Pᶜ) ∪ (O ∩ Qᶜ) := by
    intro x hx
    by_cases h' : x ∈ P
    · exact .inr ⟨hx,(h x hx).mp h'⟩
    · exact .inl ⟨hx,h'⟩
  have hd : Disjoint (O ∩ Pᶜ) (O ∩ Qᶜ) := disjoint_left.mpr fun x hp hq => hp.2 ((h x hp.1).mpr hq.2)
  exact (hc.subset_or_subset (ho.inter hP.isOpen_compl) (ho.inter hQ.isOpen_compl) hd hin).imp
    (fun hs x hx => (hs hx).2) (fun hs x hx => (hs hx).2)

theorem AngularStates.sector_blocks (D : AngularStates) (A : AngularAxis) (i : Bool) (a b : ℝ)
    (ho : ∀ x ∈ Ioo a b, A.point x ∉ D.support (diagonalState (!i)))
    (hs : ∀ x ∈ Ioo a (b-neighborAngle), A.point x ∈ D.support (diagonalState i) →
      A.point (x+neighborAngle) ∉ D.support (diagonalState i)) : ∃ bit, SectorBlocks D A i a b bit := by
  let θ := neighborAngle
  let O := Ioo a (b-θ)
  let P := A.point ⁻¹' D.support (diagonalState i)
  let Q := (fun x : ℝ => A.point (x+θ)) ⁻¹' D.support (diagonalState i)
  have ht : 0 < θ := neighborAngle_bounds.1
  have h₀ (x) (hx : x ∈ O) : A.point x ∉ D.support (diagonalState (!i)) := ho x ⟨hx.1,by linarith [hx.2]⟩
  have h₁ (x) (hx : x ∈ O) : A.point (x+θ) ∉ D.support (diagonalState (!i)) :=
    ho _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h (x) (hx : x ∈ O) : x ∈ P ↔ x ∉ Q := by
    refine ⟨hs x hx,fun hn => ?_⟩
    by_contra hp
    have H := D.fifth_of_missing i hn (h₁ x hx)
    exact (D.previous_excluded A 2 x H) (D.fullState_mem_support (D.fifth_of_missing i hp (h₀ x hx)))
  have hp : IsClosed P := (D.closedSupport _).preimage A.continuous_point
  have hq : IsClosed Q := (D.closedSupport _).preimage (A.continuous_point.comp (continuous_id.add continuous_const))
  have block (x) (hx : x ∈ Ioo (a+θ) b) : x-θ ∈ O := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rcases fixed_end hp hq isOpen_Ioo isPreconnected_Ioo h with hg | hg
  · have full (x) (hx : x ∈ O) := D.fifth_of_missing i (hg hx) (h₀ x hx)
    refine ⟨false,full,fun x hx => ?_⟩
    have H := D.full_of_missing i (h₁ _ (block x hx)) (D.next_excluded A 2 _ (full _ (block x hx)))
    simpa only [Bool.false_eq_true,ite_false,ite_true,sub_add_cancel] using H
  · have full (x) (hx : x ∈ O) := D.fifth_of_missing i (hg hx) (h₁ x hx)
    refine ⟨true,fun x hx => D.full_of_missing i (h₀ x hx) (D.previous_excluded A 2 x (full x hx)),fun x hx => ?_⟩
    simpa only [Bool.false_eq_true,ite_false,ite_true,sub_add_cancel] using full _ (block x hx)

end Lemmata.ThreeSpaceNine
