module

public import Lemmata.MatmulRank23.Binary.SmallCell

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} {i j : Fin 22}

theorem Optimal.array (h : Optimal d a b c u p x k l r y) (hs : Stage k) :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    ArrayData (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet (table d c) o)
      (onSet (lost d b u) o) (dropIndex r) (remSide m x r y) k := by
  intro m o
  have hc := h.cut.data hs
  have hv := h.cut.scheme.slice h.cut.pivot
  have hl := h.cut.lifted hs h.axis
  refine ⟨hl,hs.range,?_,?_,hc.support,?_,?_,?_,h.cut.small hs h.axis,?_,?_,?_⟩
  · rw [rows_onSet]
    exact hv.zone_dim x
  · rw [rows_onSet]
    exact hc.dim
  · rw [← hv.column_base h.axis]
    exact h.cut.split hs h.axis
  · intro i
    obtain ⟨v,hv⟩ := Function.ne_iff.mp (h.cut.scheme.cycle.nonzero i.val)
    obtain ⟨w,rfl⟩ := (axes d).surjective v
    exact ⟨w,hv⟩
  · intro i
    obtain ⟨t,ht⟩ := input_ne h.cut.pivot d (h.cut.scheme.cycle.cycle.nonzero i.val)
    exact ⟨t,by cases t <;> exact ht⟩
  · intro z hz i hi j hj he
    have hi' : gridMap l r (label m i.val) = z := (mem_filter.mp hi).2
    have hj' : gridMap l r (label m j.val) = z := (mem_filter.mp hj).2
    by_contra hn
    have hb : b i.val = b j.val := by
      apply input_eq (d := d) h.cut.pivot
      intro t
      cases t with
      | inl t => exact he (.inl t)
      | inr t => exact he (.inr t)
    exact h.different_second (mem_topSet.mpr (hi'.trans_ne hz)) (mt Subtype.ext hn) hb
      (hi'.trans hj'.symm)
  · intro z hz i hi j hj he
    have hi' : gridMap l r (label m i.val) = z := (mem_filter.mp hi).2
    have hj' : gridMap l r (label m j.val) = z := (mem_filter.mp hj).2
    by_contra hn
    exact h.different_first (mem_topSet.mpr (hi'.trans_ne hz)) (mt Subtype.ext hn) (table_eq d he)
      (hi'.trans hj'.symm)
  · intro i hi j hj he hn
    by_contra hne
    obtain ⟨v,hv⟩ := (mem_filter.mp hi).2
    obtain ⟨w,hw⟩ := (mem_filter.mp hj).2
    have ht : i.val ∈ topSet d a u p l r := by
      apply mem_topSet.mpr
      intro hz
      have hh : i ∉ gridSet (remGrid m x l r) := mt mem_grid.mp (not_not.mpr hz)
      exact hv (hl.zero_off hh (row_mem _ v))
    exact h.different_active ht (mt Subtype.ext hne) he
      (fun hh => hw (congrFun hh w)) (table_eq d hn)

end Lemmata.MatmulRank23.Binary
