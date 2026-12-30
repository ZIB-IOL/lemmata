module

public import Lemmata.MatmulRank23.Binary.Outside
public import Lemmata.MatmulRank23.Binary.Visible

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Binary

open Finset Module

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂} (h : Binary a b n q) (he : Fintype.card I = 15 + finrank F₂ (rows q))

include h he

theorem fiber_bound (x : Label) : width (rows n) (fiber a x) ≤ 1 := by
  by_cases hx : x = 0
  · have hh : fiber a x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨r,i,hi⟩ := h.seen j
      exact hi (congrFun (congrFun ((mem_fiber.mp hj).trans hx) r) i)
    exact (width_le_card _ _).trans (by simp [hh])
  obtain ⟨t,ht⟩ := regular_exists
  obtain ⟨p,hp⟩ := sample_ne ht hx
  let V := visible x t p
  let v := region a V
  let u := region a (insert x V)ᶜ
  let f := fiber a x
  have hxv : x ∉ V := invisible x t p
  have hd : Disjoint v u := by
    apply disjoint_left.mpr
    intro j hj hj'
    exact mem_compl.mp (mem_region.mp hj') (mem_insert_of_mem (mem_region.mp hj))
  have hs : v ∪ u = fᶜ := by
    ext j
    simp only [v,u,f,mem_union,mem_region,mem_compl,mem_insert,mem_fiber]
    by_cases hj : label a j = x <;> simp [hj,hxv]; tauto
  have hc : v.card + u.card + f.card = Fintype.card I := by
    rw [← card_union_of_disjoint hd,hs,card_compl_add_card]
  have hq : finrank F₂ (rows q) ≤ width (rows q) v + width (rows q) u + width (rows q) f := by
    refine le_trans ?_ (Nat.add_le_add_right (width_union (rows q) v u) _)
    have hh := width_union (rows q) (v ∪ u) f
    rw [hs]
    rwa [hs,show fᶜ ∪ f = univ by ext; simp; tauto,width_univ] at hh
  have hn : 9 ≤ width (rows n) v + width (rows n) u := by
    have hh := width_union (rows n) v u
    rwa [hs,h.outside hx] at hh
  have hv : width (rows n) v + 5 + width (rows q) v ≤ v.card := h.visible_cost ht x p hp
  have hu : width (rows n) u + width (rows q) u ≤ u.card := h.width_sum he _
  have hf : width (rows n) f + width (rows q) f ≤ f.card := by
    have hh := h.width_sum he {x}
    rwa [show region a {x} = f by ext; simp [f]] at hh
  change width (rows n) f ≤ 1
  omega

end Lemmata.MatmulRank23.Binary.Code.Binary
