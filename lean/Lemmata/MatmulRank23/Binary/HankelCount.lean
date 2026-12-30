module

public import Lemmata.MatmulRank23.Binary.TwoValues

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I] {a : Axis → I → F₂}
    {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂}

def detected (f : Fin 2 → I → F₂) := univ.filter (fun j => f 0 j ≠ 0 ∨ f 1 j ≠ 0)

omit [DecidableEq I] in
theorem Regular.detected {t : Ext} (ht : Regular t) (j : I) :
    j ∈ Code.detected f ↔ sampleRows a f t 1 j ≠ 0 := by
  change _ ↔ inc (f 0 j) + t * inc (f 1 j) ≠ 0
  rw [← not_iff_not,not_not]
  simp only [Code.detected,mem_filter,mem_univ,true_and,not_or,not_not]
  exact ⟨fun h => by simp [h.1,h.2],ht.separate⟩

omit [DecidableEq I] in
theorem Regular.shift {t : Ext} (ht : Regular t) : Regular (t+1) := by
  refine ⟨shift_parameter ht.first,?_⟩
  rw [← pow_two,CharTwo.add_sq,one_pow,pow_two,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]
  exact ht.second

namespace Hankel

variable (h : Hankel a f b n (rows q)) {t : Ext} (ht : Regular t)
    {W : Code Ext I} (hr : Rigid (sampleRows a f t) (extend ∘ b 0) (rows (extend ∘ n)) W)
    (hm : Covers (sampleRows a f t))

include h ht hr hm

theorem off_count :
    let s := detected f
    2 * width (rows (topRows n)) s + 6 + width (rows q) s ≤ s.card := by
  intro s
  have hs (r j) (hj : j ∉ s) : f r j = 0 := by
    fin_cases r <;> simp [s,detected] at hj ⊢ <;> tauto
  have hi := double_injective (onSet f s) (puncture (rows (topRows n)) s)
    (fun _ hx _ hy => h.independent ht hr hm ht.detected hx hy)
  have hl := hi.trans (Submodule.finrank_mono (h.free_orth hs))
  have hd := perp_dim (puncture (plane b ⊔ rows q) s)
  rw [Fintype.card_coe] at hd
  have he := h.free_width hs
  unfold width at *
  omega

omit hr in
theorem combined_count (hm' : Covers (sampleRows a f (t+1))) :
    let s := (detected f)ᶜ
    3 * finrank F₂ (shorten (rows (topRows n)) sᶜ) + 2 * width (rows q) s ≤ 2 * s.card := by
  intro s
  have he (v : Ext) (hv : Regular v) (hc : Covers (sampleRows a f v)) (i) (hi : i ∈ s) :
      sampleRows a f v 0 i ≠ 0 := by
    obtain ⟨r,hr⟩ := hc i
    fin_cases r
    · exact hr
    · exact absurd (((hv.detected (a := a) (f := f) i)).mpr hr) (mem_compl.mp hi)
  have := h.upper t (he _ ht hm)
  have := h.upper (t+1) (he _ ht.shift hm')
  have := h.identity_width s
  have := width_two_values t b q s
  omega

theorem rigid_cost (hm' : Covers (sampleRows a f (t+1))) :
    15 + finrank F₂ (rows q) ≤ Fintype.card I := by
  have hu := h.off_count ht hr hm
  have hv := h.combined_count ht hm hm'
  dsimp only at hv
  rw [compl_compl] at hv
  let s := detected f
  have he : width (rows (topRows n)) s + finrank F₂ (shorten (rows (topRows n)) s) = 6 :=
    (map_dim _ _).trans h.top_dim
  have hh := width_union (rows q) sᶜ s
  rw [show sᶜ ∪ s = univ by ext; simp; tauto,width_univ] at hh
  have := card_compl_add_card s
  unfold s at *
  omega

end Hankel
end Lemmata.MatmulRank23.Binary.Code
