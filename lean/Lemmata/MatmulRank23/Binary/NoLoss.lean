module

public import Lemmata.MatmulRank23.Binary.CellCount

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable {s : Finset Cell} {t : Finset I}
include h


theorem ArrayData.no_loss (hs : 0 ∉ s) (hc : gridSet g ⊆ t ∪ cells g s)
    (hl : charge (baseCode g b n) (cells g s) + width (rows q) t ≤ 2 + k) :
    charge (baseCode g b n) (cells g s) ≤ 2 := by
  have h2 := fun x hx => h.omit_two hs hc hl (x := x) hx
  have hk := h.range
  have hp : 0 < width (rows q) t := by
    by_contra! hz
    have hh : lit q ⊆ cells g s := by
      intro i hi
      apply (mem_union.mp (hc (h.lit_grid hi))).resolve_left
      intro ht
      obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
      have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
      have hm : restrict F₂ t (q l) ∈ puncture (rows q) t := ⟨_,row_mem q l,rfl⟩
      rw [he,Submodule.mem_bot] at hm
      exact hl (congrFun hm ⟨i,ht⟩)
    have := h.cells_count hs h2
    have := card_le_card hh
    have := h.many
    omega
  by_contra! hn
  have hw : width (rows q) t = finrank F₂ (rows q) := by
    apply width_exact
    intro w hw hz
    by_contra hh
    have ht : support w ⊆ cells g s := fun i hi =>
      (mem_union.mp (hc (h.lit_grid (support_lit hw hi)))).resolve_left
        (fun hi' => mem_support.mp hi (hz i hi'))
    have := h.four_flags hw hh
    have := h.flag_count hs h2 hw ht
    omega
  rw [h.extra] at hw
  omega

omit [Fintype A] in
theorem ArrayData.total : charge (baseCode g b n) univ = 11 + k := by
  rw [charge,width_univ,h.base,card_univ,h.length_eq]
  omega

theorem ArrayData.tangent (hs : 0 ∉ s) {x y : Cell} {v w : Pair} {z : Fin 2 → Pair}
    (hj : Jet x y v w z)
    (he : ∀ i, cell g i ∈ s ↔ cell g i ≠ 0 ∧ test g x i = 0 ∧ test g y i = 0) :
    ∑ a ∈ s, charge (baseCode g b n) (patch g a) ≤ 2 := by
  rw [← charge_cells _ h.split]
  let t := univ.filter (fun i => test g x i ≠ 0 ∨ test g y i ≠ 0)
  have hc : gridSet g ⊆ t ∪ cells g s := by
    intro i hi
    simp [t,he,(mem_filter.mp hi).2]
    tauto
  apply h.no_loss hs hc
  have hd : Disjoint (cells g s) t := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨_,hx,hy⟩ := (he i).mp (in_cells.mp hi)
    simp [t,hx,hy] at ht
  have hh := (charge_union (baseCode g b n) hd).trans
    ((charge_mono _ (subset_univ _)).trans_eq h.total)
  have ht := h.jet hj (s := t) (fun i hi => by simp [t] at hi; exact hi.2)
    (fun i hi => by simp [t] at hi; exact hi.1) (fun i hi => (mem_filter.mp hi).2)
  unfold charge at *
  omega

end Lemmata.MatmulRank23.Binary.Code
