module

public import Lemmata.MatmulRank23.Binary.Grid

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Square

open Module Finset

variable {I A B : Type} [Fintype I] {g : Grid I} {b : PlaneRows F₂ I}
    {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    (h : Square g b n q u)
include h

theorem slide_read (t : Ext) (i j p) :
    (slide g t i * extend (b 0 j)) ⬝ᵥ extend (n p) = inc ((g 0 i * b 0 j) ⬝ᵥ n p) := by
  simp [slide,add_mul,add_dotProduct,smul_dotProduct,extend_mul_dot,h.balanced 1 0,inc]

theorem slide_next (t : Ext) (i j p) :
    (slide g t i * extend (b 1 j)) ⬝ᵥ extend (n p) = t * inc ((g 0 i * b 0 j) ⬝ᵥ n p) := by
  simp [slide,add_mul,add_dotProduct,smul_dotProduct,extend_mul_dot,h.balanced 0 1,h.balanced 1 1,inc]

theorem slide_turn (t v : Ext) (i j p) :
    (slide g t i * turn b v j) ⬝ᵥ extend (n p) = (v+t) * inc ((g 0 i * b 0 j) ⬝ᵥ n p) := by
  rw [turn,mul_add,mul_smul_comm,add_dotProduct,smul_dotProduct,h.slide_read,h.slide_next,
    smul_eq_mul,add_mul]

theorem section_at (t : Ext) : ShortSection (slide g t) (extend ∘ g 1) (turn b t)
    (extend ∘ b 0) (extend ∘ n) (rows (extend ∘ q)) u := by
  have he (r i w) (hw : w ∈ rows (extend ∘ q)) (p) :
      (extend (g r i) * w) ⬝ᵥ extend (n p) = 0 := extend_relation (h.rel r i · p) hw
  constructor
  · intro i j p
    rw [Function.comp_apply,h.slide_turn,CharTwo.add_self_eq_zero,zero_mul]
  · intro i w hw p
    simp [slide,add_mul,add_dotProduct,smul_dotProduct,he _ _ w hw]
  · intro i j p
    simp [turn,mul_add,add_dotProduct,smul_dotProduct,h.slide_read,extend_mul_dot,
      h.balanced 1 0,h.balanced 1 1,inc]
  · exact he 1
  · intro i j p
    simp [h.slide_read,h.right,apply_ite inc]

theorem pair_at {t : Ext} (ht : Regular t) : SquarePair (slide g t) (turn b t)
    (extend ∘ n) (rows (extend ∘ q)) u (t+t*t) := by
  have hs : squared (slide g t) = slide g (t*t) := by
    funext i j
    have he (x : I → F₂) : extend x j * extend x j = extend x j := congrFun (extend_binary x) j
    simp [squared,slide,← pow_two,CharTwo.add_sq,mul_pow,show ∀ x, extend x j ^ 2 = extend x j
      from fun x => (pow_two _).trans (he x)]
  constructor
  · exact CharTwo.add_eq_zero.not.mpr ht.first.symm
  · rw [hs]
    intro w hw
    apply mem_rows_div.mpr
    intro i y hy
    change y ⬝ᵥ _ = 0
    rw [dotProduct_comm]
    exact dot_zero_rows ((h.section_at _).rel i w hw) hy
  · intro i j p
    rw [hs,Function.comp_apply,h.slide_turn,h.right]
    split <;> simp

end Lemmata.MatmulRank23.Binary.Code.Square
