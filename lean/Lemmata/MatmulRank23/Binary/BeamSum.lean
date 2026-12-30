module

public import Lemmata.MatmulRank23.Binary.BeamCost

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem beams_empty (g : Grid I) (m : A → I → F₂) : beams g m ∅ = ⊥ :=
  eq_bot_iff.mpr (beams_le (by simp))

theorem beam_sum (g : Grid I) (m : A → I → F₂) (s : Finset Cell) :
    finrank F₂ (beams g m (cells g s)) ≤ ∑ x ∈ s, finrank F₂ (beams g m (patch g x)) := by
  induction s using Finset.induction_on with
  | empty => rw [show cells g ∅ = ∅ by ext; simp,beams_empty,finrank_bot,sum_empty]
  | @insert x s hx ih =>
    rw [cells_insert,beams_union,sum_insert hx]
    exact (sup_bound _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype A] [DecidableEq I] in
theorem beam_grid (g : Grid I) (m : A → I → F₂) : beams g m (gridSet g) = beams g m univ := by
  refine le_antisymm (beams_mono g m (subset_univ (gridSet g))) ?_
  apply beams_le
  intro j hj i
  by_cases hn : cell g j = 0
  · rw [hn,show ray 0 i = 0 by rfl,show beam 0 (atPos m j) = 0 by ext; simp [beam]]
    exact Submodule.zero_mem _
  exact beam_mem g m (s := gridSet g) (mem_filter.mpr ⟨mem_univ _,hn⟩) i

def bill (m : Cell → ℕ) (x : Cell) := (if x ∈ invertibles then 2 else 1) * m x

theorem bill_sum (m : Cell → ℕ) :
    ∑ x ∈ univ.erase 0, bill m x = (∑ x ∈ univ.erase 0, m x) + unitCount m := by
  have he : invertibles = (univ.erase 0).filter (fun x => x ∈ invertibles) := by
    ext x
    by_cases hx : x = 0 <;> simp [hx,kind]
  rw [unitCount,he,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold bill
  split <;> simp [two_mul]

omit [Fintype A] [DecidableEq I] in
theorem beam_erase (g : Grid I) (m : A → I → F₂) :
    beams g m (cells g (univ.erase 0)) = beams g m univ := by
  rw [show cells g (univ.erase 0) = gridSet g by ext; simp [gridSet],beam_grid]

end Lemmata.MatmulRank23.Binary.Code
