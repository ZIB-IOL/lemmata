module

public import Lemmata.MatmulRank23.Binary.GridTests

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def dir : Axis → Pair := ![![1,0], ![0,1], ![1,1]]

def normal (i : Axis) : Pair := ![dir i 1,dir i 0]

def tile (i j : Axis) : Cell := fun r s => dir i r * dir j s

def strike (i j : Axis) : Cell := fun r s => normal i r * normal j s

def tangentAt (i j : Axis) : Cell := strike (i+1) j + strike i (j+1)

def adj (x : Cell) : Cell := ![![x 1 1,x 0 1],![x 1 0,x 0 0]]

theorem dir_ne : ∀ i, dir i ≠ 0 := by decide

theorem dirs : ∀ v : Pair, v ≠ 0 → ∃ i, dir i = v := by decide

theorem jet_at (i j : Axis) : Jet (strike i j) (tangentAt i j)
    (dir i) (dir (i+1)) (adj (tangentAt i j)) := by
  constructor
  · revert i j; decide
  · revert i j; decide
  · revert i j; decide
  · revert i j; decide

def pairCell (x y : Cell) : F₂ := ∑ r, ∑ i, x r i * y r i

theorem test_apply {I : Type} (g : Grid I) (x : Cell) (i : I) :
    test g x i = pairCell x (cell g i) := by
  simp [test,cell,pairCell]

end Lemmata.MatmulRank23.Binary.Code
