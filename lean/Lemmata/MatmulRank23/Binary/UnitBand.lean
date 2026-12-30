module

public import Lemmata.MatmulRank23.Binary.Aligned

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {t : Ext} (h : Square g b n q u) (hg : NonzeroGrid g) (ht : Regular t)
    (hr : GridRigid g b n q t) {w : I → F₂} (hw : w ∈ baseCode g b n)

theorem aligned_self (x : Cell) : aligned x x := by
  have he (v w : Pair) : detPair v w = detPair w v := by simp [detPair,mul_comm,add_comm]
  have hz (v : Pair) : detPair v v = 0 := by rw [detPair,mul_comm,CharTwo.add_self_eq_zero]
  exact ⟨hz _,CharTwo.add_eq_zero.mpr (he _ _),hz _⟩

theorem mask_union {X : Type} [DecidableEq X] (f : I → X) (p : X → Prop)
    [DecidablePred p] {C : Code F₂ I} (w : I → F₂)
    (h : ∀ x, p x → mask (univ.filter fun i => f i = x) w ∈ C) :
    mask (univ.filter fun i => p (f i)) w ∈ C := by
  let s := (univ.image f).filter p
  have he : mask (univ.filter fun i => p (f i)) w =
      ∑ x ∈ s, mask (univ.filter fun i => f i = x) w := by
    funext j
    have hu : f j ∈ univ.image f := mem_image_of_mem f (mem_univ _)
    simp [Finset.sum_apply,mask,s,hu]
  rw [he]
  exact C.sum_mem (fun x hx => h _ (mem_filter.mp hx).2)

include h hg ht hr hw

theorem GridRigid.same (x : Cell) (hc : kind x = .unit ∨ ∀ j ∉ band g (kind x), w j = 0) :
    mask (patch g x) w ∈ baseCode g b n := by
  apply h.cell_bottom (x := x) _ (by intro j hj; simp [mask,hj])
  by_cases hx : x = 0
  · have hh : patch g x = ∅ := by ext j; simp [patch,hx,hg j]
    rw [hh,show mask ∅ w = 0 by ext; simp [mask]]
    exact Submodule.zero_mem _
  have he : mask (patch g x) w = mask (univ.filter fun j => aligned x (cell g j)) w := by
    funext j
    by_cases hj : cell g j = x
    · simp [mask,patch,hj,aligned_self]
    by_cases ha : aligned x (cell g j)
    · have hz : w j = 0 := by
        rcases hc with hu|hw'
        · exact absurd (aligned_unit ha hu (hg _)).symm hj
        · apply hw'
          intro hb
          exact hj (aligned_kind ha hx (hg _) (mem_filter.mp hb).2.symm).symm
      simp [mask,hz]
    · simp [mask,patch,hj,ha]
  rw [he]
  exact GridRigid.local h hg ht hr hw x

theorem GridRigid.units : mask (band g .unit) w ∈ baseCode g b n :=
  mask_union (cell g) (fun x => kind x = .unit) w (fun x hx => GridRigid.same h hg ht hr hw x (Or.inl hx))

end Lemmata.MatmulRank23.Binary.Code
