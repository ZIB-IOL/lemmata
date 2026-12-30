module

public import Lemmata.MatmulRank23.Binary.JetDimension

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {s : Finset I} {x y : Cell}
    (h : Square g b n q u)
    {v w : Pair} {z : Fin 2 → Pair} (hj : Jet x y v w z)
    (hy : ∀ i ∉ s, test g y i = 0)
include h hj hy

theorem Square.jet (hx : ∀ i ∉ s, test g x i = 0)
    (hc : ∀ i ∈ s, test g x i ≠ 0 ∨ test g y i ≠ 0) :
    9 + width (baseCode g b n) s + width (rows q) s ≤ s.card := by
  let X := restrict F₂ s (test g x)
  let Y := restrict F₂ s (test g y)
  let D := rows (onSet (probe b v) s) ⊔ puncture (rows q) s
  let N := puncture (rows n) s
  have he (f : s → F₂) (hf : f ∈ D) :
      ∃ (c : Axis → F₂) (d : I → F₂), d ∈ rows q ∧
        f = restrict F₂ s ((∑ j, c j • probe b v j) + d) := by
    obtain ⟨a,ha,_,⟨d,hd,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp ha
    exact ⟨c,d,hd,by simp [onSet]⟩
  have ht (x : Cell) (d : I → F₂) (hd : d ∈ rows q) (f : I → F₂) (hf : f ∈ rows n) :
      (test g x * d) ⬝ᵥ f = 0 := (dotProduct_comm _ _).trans (h.test_extra x hd f hf)
  have hl : finrank F₂ N + finrank F₂ D ≤ Fintype.card ↥s := by
    apply jet_cost (x := X) (y := Y) (fun i => hc i i.property)
    · intro f hf
      obtain ⟨c,d,hd,rfl⟩ := he f hf
      rintro _ ⟨z,hz,rfl⟩
      change restrict F₂ s z ⬝ᵥ (restrict F₂ s (test g x) * restrict F₂ s _) = 0
      rw [dotProduct_comm,restricted_triple hx]
      simp [mul_add,add_dotProduct,ht _ d hd z hz,Finset.mul_sum,sum_dotProduct,smul_dotProduct,
        h.test_eval hz,hj.vanish]
    · intro f hf
      obtain ⟨c,d,hd,rfl⟩ := he f hf
      refine ⟨restrict F₂ s (∑ j, c j • probe b w j),?_⟩
      rintro _ ⟨z,hz,rfl⟩
      change restrict F₂ s z ⬝ᵥ (restrict F₂ s (test g y) * restrict F₂ s _ +
        restrict F₂ s (test g x) * restrict F₂ s _) = 0
      rw [dotProduct_comm,add_dotProduct,restricted_triple hy,restricted_triple hx]
      simp [mul_add,add_dotProduct,ht _ d hd z hz,Finset.mul_sum,sum_dotProduct,smul_dotProduct,
        h.test_eval hz,hj.deriv,CharTwo.add_self_eq_zero]
  unfold D at hl
  rw [h.jet_dim hj hy,Fintype.card_coe] at hl
  have hh : 6 + width (baseCode g b n) s ≤ finrank F₂ N := h.jet_first hj hy
  omega

end Lemmata.MatmulRank23.Binary.Code
