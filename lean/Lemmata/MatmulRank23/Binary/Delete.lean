module

public import Lemmata.MatmulRank23.Binary.Pivot

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} [Fintype I] [DecidableEq I]

theorem width_image (C : Code F₂ I) (s : Finset I) (t : Finset s) :
    width C (t.image Subtype.val) ≤ width (puncture C s) t := by
  let f : t.image Subtype.val → t := fun j =>
    ⟨(mem_image.mp j.property).choose,(mem_image.mp j.property).choose_spec.1⟩
  let L : (t → F₂) →ₗ[F₂] (t.image Subtype.val → F₂) :=
    { toFun := fun x j => x (f j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : puncture C (t.image Subtype.val) ≤ (puncture (puncture C s) t).map L := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    funext j
    exact congrArg x (mem_image.mp j.property).choose_spec.2
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

theorem Pivot.delete {z q : Axis → I → F₂} {n : Axis × Axis → I → F₂}
    (h : Pivot z q n) (s : Finset I) {a b : PlaneRows F₂ s}
    (hb : Binary a b (onSet n s) (onSet q s)) (hc : Fintype.card I = 22) :
    sᶜ.card + width (rows q) s ≤ 6 ∧ sᶜ.card ≤ 4 := by
  have hh : 16 + width (rows q) s ≤ s.card := by
    by_contra! hlt
    have hu := hb.cost
    rw [Fintype.card_coe,rows_onSet] at hu
    change 15 + width (rows q) s ≤ s.card at hu
    obtain ⟨t,ht,hr⟩ := hb.active (by
      rw [Fintype.card_coe,rows_onSet]
      change _ = 15 + width (rows q) s
      omega)
    rw [rows_onSet,rows_onSet] at hr
    have he : width (rows n) (sᶜ ∪ t.image Subtype.val) = 9 := by
      apply h.full_on
      intro j hj i
      simp only [mem_union,mem_compl,not_or,not_not] at hj
      exact ht ⟨j,hj.1⟩ (fun hm => hj.2 (mem_image.mpr ⟨_,hm,rfl⟩)) i
    have hl := width_union (rows n) sᶜ (t.image Subtype.val)
    rw [he] at hl
    have hs := hl.trans (Nat.add_le_add (width_le_card _ _) ((width_image _ s t).trans hr))
    change 9 ≤ sᶜ.card + width (rows q) s at hs
    have := card_compl_add_card s
    omega
  have := h.varying s
  have := card_compl_add_card s
  omega

end Lemmata.MatmulRank23.Binary.Code
