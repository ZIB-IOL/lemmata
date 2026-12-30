module

public import Lemmata.MatmulRank23.Binary.StableSupport

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} {a : Axis → I → F₂} {f : Fin 2 → I → F₂}
    {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}

theorem Regular.five {t : Ext} (ht : Regular t) {i j : I}
    (h : ∀ r, sampleRows a f t r i = sampleRows a f t r j) :
    (∀ l, a l i = a l j) ∧ (∀ r, f r i = f r j) := by
  have he : inc (a 0 i + a 0 j) + t * inc (a 1 i + a 1 j) + t*t * inc (a 2 i + a 2 j) = 0 := by
    simp only [map_add,mul_add,add_add_add_comm (inc _) (inc _),add_add_add_comm (_ + _) (_ + _)]
    exact CharTwo.add_eq_zero.mpr (h 0)
  have he' : inc (f 0 i + f 0 j) + t * inc (f 1 i + f 1 j) = 0 := by
    rw [map_add,map_add,mul_add,add_add_add_comm]
    exact CharTwo.add_eq_zero.mpr (h 1)
  obtain ⟨hu,hv,hw⟩ := ht.triple he
  obtain ⟨hx,hy⟩ := ht.separate he'
  constructor <;> intro l <;> apply CharTwo.add_eq_zero.mp <;> fin_cases l <;> assumption

variable [Fintype I] [Fintype A]

theorem Hankel.support (h : Hankel a f b n (rows q)) (ha : ActiveFive a f)
    (he : Fintype.card I = 14 + finrank F₂ (rows q))
    (s : Finset I) (hs : ∀ j ∈ s, ∃ l, q l j ≠ 0) {r : ℕ}
    (hr : ∀ j, (univ.filter fun i => (∀ l, a l i = a l j) ∧ ∀ u, f u i = f u j).card ≤ r) :
    s.card ≤ finrank F₂ (rows q) * r := by
  classical
  obtain ⟨t,ht⟩ := regular_exists
  rw [← extend_dim]
  apply stable_support (h.stable ha he ht)
  · intro j hj
    obtain ⟨l,hl⟩ := hs j hj
    exact ⟨_,row_mem (extend ∘ q) l,by simpa [extend] using hl⟩
  · intro j
    refine le_trans (card_le_card ?_) (hr j)
    intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi ⊢
    exact ht.five hi

end Lemmata.MatmulRank23.Binary.Code
