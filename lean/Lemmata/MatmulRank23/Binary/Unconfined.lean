module

public import Lemmata.MatmulRank23.Binary.FourFlags

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.spread {x : Cell} {w : I → F₂} (hw : w ∈ rows q)
    (hs : support w ⊆ patch g x) : w = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi : i ∈ support w := mem_support.mpr hi
  have hx : x ≠ 0 := (mem_filter.mp (hs hi)).2 ▸
    (mem_filter.mp (h.lit_grid (support_lit hw hi))).2
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hr
  have h1 : x r t = 1 := (bits _).resolve_left ht
  have hg (j) (hj : j ∈ support w) : cell g j = x := (mem_filter.mp (hs hj)).2
  have he : g r t * w = w := by
    funext j
    by_cases hj : j ∈ support w
    · have h2 : g r t j = 1 := (congrFun (congrFun (hg j hj) r) t).trans h1
      simp [h2]
    · simp [show w j = 0 by simpa using hj]
  have hp : w ∈ perp (rows n) := by
    have hh := h.le_relations hw
    rw [relations,perp_mul,mem_div] at hh
    rw [← he]
    exact hh _ (row_mem _ (r,t))
  have hz (v : I → F₂) (hv : v ∈ perp (rows n)) (ht : support v ⊆ support w)
      (a : F₂) (ha : ∀ j ∈ support v, e j = a) : v = 0 :=
    no_tiny h.first (h.diffN x hx) hv (ht.trans hs)
      (h.small _ (fun j hj l hl => ⟨(hg _ (ht hj)).trans (hg _ (ht hl)).symm,
        (ha _ hj).trans (ha _ hl).symm⟩))
  have ho : e * w = 0 := by
    apply hz _ (h.orth w hw) _ 1
    · intro j hj
      exact (bits _).resolve_left (left_ne_zero_of_mul (show e j * w j ≠ 0 from (mem_support (w := e * w) (i := j)).mp hj))
    · intro j hj
      exact mem_support.mpr (right_ne_zero_of_mul (show e j * w j ≠ 0 from (mem_support (w := e * w) (i := j)).mp hj))
  apply hn
  apply hz w hp (Subset.refl _) 0
  intro j hj
  exact (mul_eq_zero.mp (congrFun ho j)).resolve_right (mem_support.mp hj)

end Lemmata.MatmulRank23.Binary.Code
