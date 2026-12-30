module

public import Lemmata.MatmulRank23.Binary.HankelCount

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} {a : Axis → I → F₂} {f : Fin 2 → I → F₂}
    {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}

theorem Regular.triple {t : Ext} (ht : Regular t) {u v w : F₂}
    (h : inc u + t * inc v + t*t * inc w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have hv := ht.middle _ _ _ h
  rw [hv,mul_zero,add_zero] at h
  have he : inc u + t * inc w = 0 := by
    have hu : inc u * inc u = inc u := by rcases bits u with rfl|rfl <;> simp
    have hw : inc w * inc w = inc w := by rcases bits w with rfl|rfl <;> simp
    apply sq_eq_zero_iff.mp
    rwa [CharTwo.add_sq,mul_pow,pow_two,pow_two,pow_two,hu,hw]
  exact ⟨(ht.separate he).1,by simpa using hv,(ht.separate he).2⟩

def ActiveFive (a : Axis → I → F₂) (f : Fin 2 → I → F₂) : Prop :=
  ∀ j, (∀ i, a i j = 0) → (∀ r, f r j = 0) → False

theorem ActiveFive.covers (ha : ActiveFive a f) {t : Ext} (ht : Regular t) :
    Covers (sampleRows a f t) := by
  intro j
  by_contra! h
  obtain ⟨hu,hv,hw⟩ := ht.triple (u := a 0 j) (v := a 1 j) (w := a 2 j) (h 0)
  obtain ⟨hi,hj⟩ := ht.separate (x := f 0 j) (y := f 1 j) (h 1)
  exact ha j (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)

variable [Fintype I]

namespace Hankel

variable (h : Hankel a f b n (rows q))
include h

theorem dim : finrank F₂ (rows n) = 9 := by
  let l (p : Axis × Axis) : I → F₂ := if p.1 = 2 then f 0 * b 0 p.2
    else a p.1 * b 0 p.2
  have he (p u) : l p ⬝ᵥ n u = if p = u then 1 else 0 := by
    obtain ⟨i,j⟩ := p
    obtain ⟨r,s⟩ := u
    fin_cases i <;> fin_cases r <;> simp [l,h.top,h.last,edge]
  rw [dual_dim he,Fintype.card_prod,Fintype.card_fin]

theorem stable [Fintype A] (ha : ActiveFive a f) (he : Fintype.card I = 14 + finrank F₂ (rows q))
    {t : Ext} (ht : Regular t) (i) :
    Preserves (rows (extend ∘ q)) (sampleRows a f t i) := by
  classical
  rcases (h.over_field.section_at t).branches
    (h.over_field.square_at ht.first (sample_square t)) (ha.covers ht)
    (by rw [extend_dim,extend_dim,h.dim,he]) with hh|hr
  · exact hh i
  · have := h.rigid_cost ht hr (ha.covers ht) (ha.covers ht.shift)
    omega

end Hankel
end Lemmata.MatmulRank23.Binary.Code
