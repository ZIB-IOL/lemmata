module

public import Lemmata.MatmulRank23.Binary.Oriented

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset

variable {a b c : Labels} {d : Bool} (h : Oriented d a b c) {u : Vec} {p : Axis} (hp : u p = 1)

theorem projected_zero {l : Fin 22} (hl : l ∉ exterior d a u p) (r i) :
    projected d a u p r i l = 0 := by
  by_contra hn
  exact hl (mem_filter.mpr ⟨mem_univ _,r,i,hn⟩)

include h hp

theorem Oriented.quotient :
    let s := exterior d a u p
    Binary (fun r => onSet (projected d a u p r) s)
      (fun r j => Code.restrict F₂ s (coord d b j (p.succAbove r)))
      (onSet (table d c) s) (onSet (lost d b u) s) := by
  intro s
  have hz (r i l) (hl : l ∉ s) := projected_zero hl r i
  constructor
  · intro r t i j k
    simp only [onSet,Function.comp_apply,restricted_triple (hz r i)]
    simp [projected,add_mul,add_dotProduct,smul_dotProduct,h _ _ _ _ _, (Fin.succAbove_ne p t).symm]
  · intro r i j k
    simp only [onSet,Function.comp_apply,restricted_triple (hz r i)]
    simp only [projected,add_mul,smul_mul_assoc,add_dotProduct,smul_dotProduct,h.lost_pair,hp,smul_eq_mul]
    split <;> simp [CharTwo.add_self_eq_zero]
  · intro l
    exact (mem_filter.mp l.property).2

theorem Oriented.delete :
    let s := exterior d a u p
    sᶜ.card + width (rows (lost d b u)) s ≤ 6 ∧ sᶜ.card ≤ 4 :=
  (h.pivot hp).delete _ (h.quotient hp) (Fintype.card_fin _)

end Lemmata.MatmulRank23.Binary
