module

public import Lemmata.MatmulRank23.Binary.Tiny
public import Lemmata.MatmulRank23.Binary.ColumnWidth
public import Lemmata.MatmulRank23.Binary.Testing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype A] {n : A → I → F₂} {s : Finset I}

theorem distinct_bound (hd : DistinctOn n s) (hn : ∀ i ∈ s, ∃ l, n l i ≠ 0) :
    s.card < 2 ^ width (rows n) s := by
  classical
  let m := fun (i : s) j => n j i.val
  let D := rows m
  let f : s → D := fun i => ⟨m i,row_mem m i⟩
  have hi : Function.Injective f := fun i j he => Subtype.ext (hd i i.property j j.property
    (fun l => congrFun (congrArg Subtype.val he) l))
  have hs : ¬Function.Surjective f := by
    intro h
    obtain ⟨i,hi⟩ := h 0
    obtain ⟨l,hl⟩ := hn i i.property
    exact hl (congrFun (congrArg Subtype.val hi) l)
  have := Fintype.card_lt_of_injective_not_surjective f hi hs
  rw [Fintype.card_coe,binary_size] at this
  rw [width,puncture_rows,rows_flip]
  exact this

theorem affine_bound (hd : DistinctOn n s) {w : I → F₂} (hw : w ∈ rows n)
    (hs : ∀ i ∈ s, w i ≠ 0) : 2*s.card ≤ 2 ^ width (rows n) s := by
  classical
  let m := fun (i : s) j => n j i.val
  let D := rows m
  let f : s → D := fun i => ⟨m i,row_mem m i⟩
  have hi : Function.Injective f := fun i j he => Subtype.ext (hd i i.property j j.property
    (fun l => congrFun (congrArg Subtype.val he) l))
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  let v : D → F₂ := fun x => c ⬝ᵥ x.val
  let a : D → ℕ := fun x => if v x = 0 then 0 else 1
  have hh := twice_sum_bit_le v (fun x y => dotProduct_add _ _ _)
  have he : ∑ i, a (f i) = s.card := by
    have hc (i : s) : v (f i) ≠ 0 := by
      simpa [dotProduct,v,f,m,Finset.sum_apply] using hs i i.property
    simp [a,hc]
  have hu : ∑ i, a (f i) ≤ ∑ x, a x := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [binary_size] at hh
  rw [width,puncture_rows,rows_flip,← he]
  exact (Nat.mul_le_mul_left 2 hu).trans hh

end Lemmata.MatmulRank23.Binary.Code
