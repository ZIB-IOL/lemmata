module

public import Lemmata.MatmulRank23.Binary.PrivateRow

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} (h : Square g b n q u) {w : I → Ext} (hw : w ∈ rows (extend ∘ n))
variable (hg : NonzeroGrid g)
    (he : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) = Fintype.card I)

theorem triple_bound {X : Type} [AddCommGroup X] [Module Ext X] [FiniteDimensional Ext X]
    (D : Axis → Submodule Ext X) (h : 4 ≤ finrank Ext (D 0 ⊔ D 1 ⊔ D 2 : Submodule Ext X)) :
    ∃ i, 2 ≤ finrank Ext (D i) := by
  by_contra! hh
  have := Submodule.finrank_sup_add_finrank_inf_eq (D 0) (D 1)
  have := Submodule.finrank_sup_add_finrank_inf_eq (D 0 ⊔ D 1) (D 2)
  have := hh 0
  have := hh 1
  have := hh 2
  omega

include h hg he

theorem Square.big_row (hn : ¬SplitBy g (rows q)) :
    ∃ d, 4 + width (rows q) (inRow g d) ≤ width (rows (inputs b q)) (inRow g d) := by
  obtain ⟨t,ht⟩ := regular_exists
  have hr := h.rigid hg he hn ht
  have hh := (GridRigid.four h hg ht hr he).trans
    (Submodule.finrank_mono (GridRigid.into_rows h hg ht hr))
  obtain ⟨i,hi⟩ := triple_bound (rowPart g b q) hh
  have hm := hi.trans (Submodule.finrank_map_le _ _)
  exact ⟨i,(Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _).trans (pure_width b q _)⟩

end Lemmata.MatmulRank23.Binary.Code
