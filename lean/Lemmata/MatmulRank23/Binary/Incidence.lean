module

public import Lemmata.MatmulRank23.Binary.Tile

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def through (i j : Axis) : Finset Cell :=
  univ.filter (fun x => x ≠ 0 ∧ pairCell (strike i j) x = 0 ∧ pairCell (tangentAt i j) x = 0)

def invertibles : Finset Cell := univ.filter (fun x => kind x = .unit)

@[simp] theorem in_through {i j : Axis} {x : Cell} :
    x ∈ through i j ↔ x ≠ 0 ∧ pairCell (strike i j) x = 0 ∧ pairCell (tangentAt i j) x = 0 := by
  simp [through]

@[simp] theorem in_invertibles {x : Cell} : x ∈ invertibles ↔ kind x = .unit := by
  simp [invertibles]

theorem through_iff {x : Cell} {i j : Axis} :
    x ∈ through i j ↔ x = tile i j ∨ kind x = .unit ∧ mix x (normal i) = dir j := by
  rw [in_through]
  revert x i j
  decide

theorem classify_cell {x : Cell} (hx : x ≠ 0) : x ∈ invertibles ∨ ∃ i j, x = tile i j := by
  rw [in_invertibles]
  revert hx x
  decide

theorem tile_distinct : ∀ i j k l, tile i j = tile k l ↔ i = k ∧ j = l := by decide

theorem tile_not_unit : ∀ i j, kind (tile i j) ≠ .unit := by decide

theorem tile_ne : ∀ i j, tile i j ≠ 0 := by decide

theorem mix_unit : ∀ x : Cell, kind x = .unit → ∀ i, mix x (normal i) ≠ 0 := by decide

end Lemmata.MatmulRank23.Binary.Code
