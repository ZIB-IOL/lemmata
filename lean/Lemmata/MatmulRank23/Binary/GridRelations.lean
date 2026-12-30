module

public import Lemmata.MatmulRank23.Binary.GridPuncture

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}

def relations (g : Grid I) (n : A → I → F₂) : Code F₂ I :=
  perp (rows (Function.uncurry g) * rows n)

theorem mem_relations {w : I → F₂} :
    w ∈ relations g n ↔ ∀ r i p, (g r i * w) ⬝ᵥ n p = 0 := by
  rw [relations,vanishes_rows]
  have he (r i p) : (g r i * n p) ⬝ᵥ w = (g r i * w) ⬝ᵥ n p := by simp [dotProduct,mul_right_comm]
  exact ⟨fun h r i p => (he r i p).symm.trans (h (r,i) p),
    fun h j p => (he _ _ _).trans (h j.1 j.2 p)⟩

namespace Square

variable (h : Square g b n q u)
include h

theorem le_relations : rows q ≤ relations g n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact mem_relations.mpr (fun r i p => h.rel r i j p)

theorem exact_relations [Fintype A] (hg : NonzeroGrid g)
    (he : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) = Fintype.card I) :
    rows q = relations g n := by
  classical
  let C := relations g n
  let _ := Fintype.ofFinite C
  let m : C → I → F₂ := Subtype.val
  have hh : Square g b n m u :=
    ⟨h.balanced,fun r i j p => mem_relations.mp j.property r i p,h.right⟩
  have hl : C ≤ rows m := fun x hx => row_mem m ⟨x,hx⟩
  have hd := hh.cost hg
  apply Submodule.eq_of_le_of_finrank_le h.le_relations
  exact (Submodule.finrank_mono hl).trans (by omega)

end Square

end Lemmata.MatmulRank23.Binary.Code
