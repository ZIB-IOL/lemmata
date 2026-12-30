module

public import Lemmata.MatmulRank23.Binary.Narrow

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis}

def crossRow (a : PlaneRows F₂ I) (l : Vec) (p : Axis) (r i : Fin 2) :=
  a r (p.succAbove i) + l (p.succAbove i) • a r p

omit [Fintype I] [DecidableEq I] in
theorem Narrow.cross (h : Narrow a s l p) (r i) (j) (hj : j ∉ s) :
    crossRow a l p r i j = 0 := by
  simp only [crossRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [h.aligned _ (p.succAbove i) _ hj,CharTwo.add_self_eq_zero]

theorem Slice.square_find (h : Slice a b n q) (hl : Narrow a s l p) :
    ∃ v ⊆ s, width (rows n) v + 5 + width (rows q) v ≤ v.card := by
  classical
  obtain ⟨t,ht⟩ := regular_exists
  let L : Axis → Ext := inc ∘ l
  have hp : L p = 1 := by simp [L,hl.pivot]
  let a' := fun r => extend ∘ a r
  let m := testRows p L (moving a' t)
  let dm := diffRows p L 0 (moving a' t) (a' 1)
  let v := univ.filter (fun j => ∃ i, m i j ≠ 0)
  have he (i j) : m i j =
      inc (crossRow a l p 0 i j) + t * inc (crossRow a l p 1 i j) := by
    simp only [m,testRows,hp,inv_one,one_smul,project,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,moving,a',L,extend,Function.comp_apply,crossRow,map_add,map_mul]
    ring
  have hd (i j) : dm i j = inc (crossRow a l p 1 i j) := by
    simp [dm,diffRows,project,L,hl.pivot,extend,a',crossRow]
    exact Algebra.smul_def _ _
  have hm (i j) (hj : j ∉ v) : m i j = 0 := by
    by_contra hn
    exact hj (mem_filter.mpr ⟨mem_univ _,i,hn⟩)
  have hd' (i j) (hj : j ∉ v) : dm i j = 0 := by
    rw [hd]
    exact ht.middle (crossRow a l p 0 i j) _ 0 (by simpa [he] using hm i j hj)
  have hc : Covers (restrict Ext v ∘ m) := fun j => (mem_filter.mp j.property).2
  have hh := ((h.full.projected t p L 0 (by simp [hp])).on_set v hm hd').cost hc
  refine ⟨v,?_,?_⟩
  · intro j hj
    by_contra hn
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    exact hi (by simp [he,hl.cross _ _ j hn])
  · rw [← puncture_dim,← puncture_dim,← Fintype.card_coe,puncture_rows]
    exact hh

end Lemmata.MatmulRank23.Binary.Code
