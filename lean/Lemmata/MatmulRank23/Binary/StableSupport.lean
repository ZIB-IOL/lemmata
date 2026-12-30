module

public import Lemmata.MatmulRank23.Binary.HankelStable

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A B : Type} [Field k] [Fintype I]

theorem Preserves.level [DecidableEq I] [DecidableEq (B → k)]
    {C : Code k I} {m : B → I → k} (h : ∀ i, Preserves C (m i)) (x : B → k) :
    Preserves C (indicator k (univ.filter fun j => (fun i => m i j) = x)) := by
  apply selector
  intro j hj
  simp only [mem_filter,mem_univ,true_and,funext_iff] at hj
  push Not at hj
  obtain ⟨i,hi⟩ := hj
  refine ⟨m i - x i • (1 : I → k),?_,by simpa [sub_eq_zero] using hi,?_⟩
  · intro w hw
    rw [sub_mul,smul_mul_assoc,one_mul]
    exact C.sub_mem (h i _ hw) (C.smul_mem _ hw)
  · intro l hl
    have hh : m i l = x i := congrFun (mem_filter.mp hl).2 i
    simp [hh]

theorem stable_support [Fintype B] [DecidableEq k] {C : Code k I} {m : B → I → k}
    (h : ∀ i, Preserves C (m i)) (s : Finset I)
    (hs : ∀ j ∈ s, ∃ w ∈ C, w j ≠ 0) {r : ℕ}
    (hr : ∀ j, (univ.filter fun l => ∀ i, m i l = m i j).card ≤ r) :
    s.card ≤ finrank k C * r := by
  classical
  let L (j : I) := fun i => m i j
  let U := s.image L
  have he (x : U) : ∃ j, L j = x.val ∧ ∃ w ∈ C, w j ≠ 0 := by
    obtain ⟨j,hj,hx⟩ := mem_image.mp x.property
    exact ⟨j,hx,hs _ hj⟩
  choose j hj w hw hn using he
  let F (x : U) := univ.filter (fun i => L i = x.val)
  let v (x : U) := (w x (j x))⁻¹ • (indicator k (F x) * w x)
  have hv : rows v ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact C.smul_mem _ (Preserves.level h x.val _ (hw x))
  have hd (x y : U) : Pi.single (j x) (1 : k) ⬝ᵥ v y = if x = y then 1 else 0 := by
    rw [single_dotProduct,one_mul]
    by_cases hxy : x = y
    · subst y
      simp [v,indicator,F,hj,hn]
    · simp [v,indicator,F,hj,hxy,show x.val ≠ y.val from mt Subtype.ext hxy]
  have hc := Submodule.finrank_mono hv
  rw [dual_dim hd,Fintype.card_coe] at hc
  refine le_trans ?_ (Nat.mul_le_mul_right r hc)
  have hu : s ⊆ univ.filter (fun i => L i ∈ U) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem L hi⟩
  apply (card_le_card hu).trans
  rw [← sum_card_fiberwise_eq_card_filter univ U L,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  simpa only [L,funext_iff] using hr i

end Lemmata.MatmulRank23.Binary.Code
