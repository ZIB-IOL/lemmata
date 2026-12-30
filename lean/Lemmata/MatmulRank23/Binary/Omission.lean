module

public import Lemmata.MatmulRank23.Binary.CellUnions

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable {s : Finset Cell} {t : Finset I}
include h


theorem ArrayData.cells_q (hs : 0 ∉ s) :
    width (rows q) (cells g s) ≤ charge (baseCode g b n) (cells g s) := by
  rw [charge_cells _ h.split]
  apply (width_cells _ _ _).trans
  apply sum_le_sum
  intro x hx
  exact (Submodule.finrank_mono (Submodule.map_mono (rows_sub_inputs b q))).trans
    (h.patch_cost (fun he => hs (he ▸ hx)))

/-- If a set of omitted cells and the surviving relation space together
cost at most two more than the dimension of Q, each cell costs at most two. -/
theorem ArrayData.omit_two (hs : 0 ∉ s) (hc : gridSet g ⊆ t ∪ cells g s)
    (hl : charge (baseCode g b n) (cells g s) + width (rows q) t ≤ 2 + k)
    {x : Cell} (hx : x ∈ s) : charge (baseCode g b n) (patch g x) ≤ 2 := by
  let r := s.erase x
  have hr : x ∉ r := notMem_erase _ _
  have he : s = insert x r := (insert_erase hx).symm
  have hd : width (rows q) (t ∪ cells g r) = k := by
    rw [← h.extra]
    apply width_exact
    intro w hw hz
    apply h.spread (x := x) hw
    intro i hi
    have hh := hc (h.lit_grid (support_lit hw hi))
    rw [he,cells_insert,mem_union,mem_union] at hh
    by_contra hn
    exact mem_support.mp hi (hz i (mem_union.mpr (hh.imp_right fun h' => h'.resolve_left hn)))
  have ht := width_union (rows q) t (cells g r)
  have := h.cells_q (s := r) (fun h0 => hs (mem_of_mem_erase h0))
  rw [he,cells_insert] at hl
  have := charge_union (baseCode g b n) (patch_disjoint g hr)
  omega

end Lemmata.MatmulRank23.Binary.Code
