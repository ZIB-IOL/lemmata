module

public import Lemmata.MatmulRank23.Binary.Charge

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {g : Grid I} {x : Cell} {s : Finset Cell}

def cells (g : Grid I) (s : Finset Cell) := univ.filter (fun i => cell g i ∈ s)

omit [DecidableEq I] in
@[simp] theorem in_cells {i : I} : i ∈ cells g s ↔ cell g i ∈ s := by simp [cells]

omit [DecidableEq I] in
@[simp] theorem in_patch {i : I} : i ∈ patch g x ↔ cell g i = x := by simp [patch]

theorem cells_insert (g : Grid I) (s : Finset Cell) (x : Cell) :
    cells g (insert x s) = patch g x ∪ cells g s := by ext; simp

omit [DecidableEq I] in
theorem patch_disjoint (g : Grid I) (hx : x ∉ s) : Disjoint (patch g x) (cells g s) :=
  disjoint_left.mpr fun _ hi hj => hx (in_patch.mp hi ▸ in_cells.mp hj)

theorem charge_cells (C : Code F₂ I) (hs : SplitBy g C) (s : Finset Cell) :
    charge C (cells g s) = ∑ x ∈ s, charge C (patch g x) := by
  induction s using Finset.induction_on with
  | empty => simp [charge,cells]
  | @insert x s hx ih =>
    rw [cells_insert,sum_insert hx,← ih]
    unfold charge
    rw [card_union_of_disjoint (patch_disjoint g hx),
      ← width_split C (patch_disjoint g hx) (hs x)]
    have := width_le_card C (patch g x)
    have := width_le_card C (cells g s)
    omega

theorem width_cells (C : Code F₂ I) (g : Grid I) (s : Finset Cell) :
    width C (cells g s) ≤ ∑ x ∈ s, width C (patch g x) := by
  induction s using Finset.induction_on with
  | empty => exact (width_le_card _ _).trans (by simp [cells])
  | @insert x s hx ih =>
    rw [cells_insert,sum_insert hx]
    exact (width_union _ _ _).trans (Nat.add_le_add_left ih _)

omit [DecidableEq I] in
theorem sub_count {t : Finset I} (ht : t ⊆ cells g s) :
    t.card = ∑ x ∈ s, (t.filter (fun i => cell g i = x)).card := by
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  exact fun i hi => in_cells.mp (ht hi)

end Lemmata.MatmulRank23.Binary.Code
