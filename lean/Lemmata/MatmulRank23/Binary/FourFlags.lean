module

public import Lemmata.MatmulRank23.Binary.SupportWidth

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem width_positive {I A : Type} {n : A → I → F₂} {s : Finset I}
    (hn : Covers n) (hs : s.Nonempty) : 0 < width (rows n) s := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨l,hl⟩ := hn i
  by_contra! h
  have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hh : restrict F₂ s (n l) ∈ puncture (rows n) s := ⟨_,row_mem n l,rfl⟩
  rw [he,Submodule.mem_bot] at hh
  exact hl (congrFun hh ⟨i,hi⟩)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.four_flags {w : I → F₂} (hw : w ∈ rows q) (hn : w ≠ 0) :
    4 ≤ (support w).card := by
  let s := support w
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi : i ∈ s := mem_support.mpr hi
  have hp := width_positive h.covers (s := s) ⟨i,hi⟩
  have hp' := width_positive h.first (s := s) ⟨i,hi⟩
  have hh : width (rows (five g e)) s + width (rows n) s ≤ s.card := support_width (h.five_orth hw)
  have hc : 2 ≤ s.card := by omega
  by_contra! hlt
  change s.card < 4 at hlt
  have hr : width (rows (five g e)) s ≤ 1 := by
    by_contra! he
    have hg : width (rows n) s ≤ 1 := by omega
    have hd : DistinctOn q s := fun j hj l hl heq =>
      h.flags _ (support_lit hw hj) _ (support_lit hw hl) (funext heq)
        (narrow_constant h.first hg hj hl)
    have hm := (affine_bound hd hw (fun _ hj => mem_support.mp hj)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        ((width_le _ _).trans (h.extra.le.trans (show k ≤ 2 by have := h.range; omega))))
    norm_num at hm
    omega
  have hf (j) (hj : j ∈ s) (l) (hl : l ∈ s) :
      cell g j = cell g l ∧ e j = e l :=
    ⟨funext fun r => funext fun t => narrow_constant h.covers hr hj hl (some (r,t)),
      narrow_constant h.covers hr hj hl none⟩
  have := h.small s hf
  have hg : width (rows n) s ≤ 1 := by omega
  have hx := (mem_filter.mp (h.lit_grid (support_lit hw hi))).2
  have hd : DistinctOn n s := fun j hj l hl =>
    h.diffN _ hx j (mem_filter.mpr ⟨mem_univ _,(hf j hj i hi).1⟩)
      l (mem_filter.mpr ⟨mem_univ _,(hf l hl i hi).1⟩)
  have hm := (distinct_bound hd (fun j _ => h.first j)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
  omega

end Lemmata.MatmulRank23.Binary.Code
