module

public import Lemmata.MatmulRank23.Binary.FreeRow

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Hankel

open Module Finset

variable {I A : Type} [Fintype I] {a : Axis → I → F₂} {f : Fin 2 → I → F₂}
    {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Hankel a f b n (rows q))

include h

theorem identity_pair (p u : ShortIndex) :
    ((a 0 + a 2) * flat b p) ⬝ᵥ topRows n u = if p = u then 1 else 0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨r,k⟩ := u
  fin_cases i <;> fin_cases r <;>
    simp [flat,topRows,idx,edge,add_mul,add_dotProduct,h.top]

theorem top_dim : finrank F₂ (rows (topRows n)) = 6 := by
  rw [dual_dim (l := fun p => (a 0 + a 2) * flat b p) h.identity_pair,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem identity_width (s : Finset I) [DecidableEq I] :
    finrank F₂ (shorten (rows (topRows n)) sᶜ) + width (rows q) s ≤
      width (plane b ⊔ rows q) s := by
  let D := shorten (rows (topRows n)) sᶜ
  let L := ((restrict F₂ s).comp (LinearMap.mulLeft F₂ (a 0 + a 2))).domRestrict D
  have he (x : D) (y : I → F₂) :
      restrict F₂ s y ⬝ᵥ L x = ((a 0 + a 2) * y) ⬝ᵥ x.val := by
    change restrict F₂ s y ⬝ᵥ restrict F₂ s ((a 0 + a 2) * x.val) = _
    rw [restricted_dot,sum_subset (subset_univ s) (by
      intro i _ hi
      simp [(mem_shorten.mp x.property).2 i (mem_compl.mpr hi)])]
    simp [dotProduct,mul_left_comm,mul_assoc]
  have hz (x : D) (hx : L x ∈ perp (puncture (plane b ⊔ rows q) s)) : x = 0 := by
    apply Subtype.ext
    apply dual_zero (l := fun p => (a 0 + a 2) * flat b p) h.identity_pair x.property.1
    intro p
    rw [← he]
    exact hx _ ⟨_,Submodule.mem_sup_left (row_mem (flat b) p),rfl⟩
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hz x (by rw [hx]; exact Submodule.zero_mem _)
  have hd : LinearMap.range L ⊓ perp (puncture (plane b ⊔ rows q) s) = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    rintro _ ⟨x,rfl⟩ hx
    rw [hz x hx,map_zero]
  have ho : puncture (rows q) s ≤ perp (LinearMap.range L) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨x,rfl⟩
    change L x ⬝ᵥ restrict F₂ s y = 0
    rw [dotProduct_comm,he]
    apply dot_zero_rows (m := topRows n) _ x.property.1
    intro p
    simp [add_mul,add_dotProduct,h.atop _ y hy,topRows]
  have hh := dual_growth hd (Submodule.map_mono le_sup_right) ho
  rwa [LinearMap.finrank_range_of_inj hi] at hh

end Lemmata.MatmulRank23.Binary.Code.Hankel
