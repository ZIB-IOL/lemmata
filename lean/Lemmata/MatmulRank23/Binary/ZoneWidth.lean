module

public import Lemmata.MatmulRank23.Binary.DyadAxis
public import Lemmata.MatmulRank23.Binary.SplitBound

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {x : Label}

omit [DecidableEq I] in
theorem width_one (a : PlaneRows F₂ I) (x : Label) : width (plane a) (zone a x) ≤ 1 := by
  let m := fun _ : Unit => Function.uncurry x
  refine le_trans (width_by_columns (flat a) _ (D := rows m) ?_) (rows_card m)
  intro j hj
  change Function.uncurry (label a j) ∈ _
  rcases mem_zone.mp hj with hh|hh
  · rw [hh]
    exact Submodule.zero_mem _
  · rw [hh]; exact row_mem m ()

theorem Slice.zone_dim (h : Slice a b n q) (x : Label) : width (rows n) (zone a x)ᶜ = 9 := by
  have hh : width (rows n) (zone a x)ᶜ ≤ 9 := (width_le _ _).trans (rows_card _)
  have he := width_one a x
  by_contra hn
  obtain ⟨_,_,_,hc⟩ := h.narrow (s := (zone a x)ᶜ)
    (by rw [compl_compl]; omega) (by omega)
  rw [compl_compl] at hc
  omega

variable {l : Vec} {p : Axis} {y : Pair}

def grid (a : PlaneRows F₂ I) (l : Vec) (p : Axis) : Grid I := crossRow a l p

def side (a : PlaneRows F₂ I) (p : Axis) (y : Pair) : I → F₂ := fun j => sideMap p y (label a j)

omit [Fintype I] [DecidableEq I] in
theorem cell_grid (a : PlaneRows F₂ I) (l p j) :
    cell (grid a l p) j = gridMap l p (label a j) := rfl

variable (ha : DyadAxis x l p y)
include ha

omit [DecidableEq I] in
theorem DyadAxis.zone (j : I) :
    j ∈ Lemmata.MatmulRank23.Binary.zone a x ↔ cell (grid a l p) j = 0 ∧ side a p y j = 0 :=
  mem_zone.trans (ha.kernel _).symm

theorem DyadAxis.narrow (a : PlaneRows F₂ I) : Narrow a (Lemmata.MatmulRank23.Binary.zone a x)ᶜ l p := by
  refine ⟨ha.pivot,?_⟩
  intro r i k hk
  have hh := (ha.zone k (a := a)).mp (not_not.mp (mt mem_compl.mpr hk))
  exact (grid_zero (z := label a k) ha.pivot).mp hh.1 r i

end Lemmata.MatmulRank23.Binary.Code
