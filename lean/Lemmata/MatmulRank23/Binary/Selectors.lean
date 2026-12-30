module

public import Lemmata.MatmulRank23.Binary.TightProduct

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I]

def Preserves (C : Code k I) (m : I → k) : Prop := ∀ w ∈ C, m * w ∈ C

omit [Fintype I] in
theorem Preserves.complement {C : Code k I} {m : I → k} (h : Preserves C m) :
    Preserves C (1 - m) := by
  intro w hw
  rw [sub_mul,one_mul]
  exact C.sub_mem hw (h w hw)

omit [Fintype I] in
theorem Preserves.product {C : Code k I} {m n : I → k} (h : Preserves C m) (g : Preserves C n) :
    Preserves C (m * n) := by
  intro w hw
  rw [mul_assoc]
  exact h _ (g _ hw)

omit [Fintype I] in
theorem Preserves.scale {C : Code k I} {m : I → k} (h : Preserves C m) (c : k) :
    Preserves C (c • m) := by
  intro w hw
  rw [smul_mul_assoc]
  exact C.smul_mem _ (h w hw)

def indicator (k : Type) [Field k] (s : Finset I) [DecidableEq I] : I → k :=
  fun i => if i ∈ s then 1 else 0

/-- Interpolation only needs a separator for each excluded point. -/
theorem selector [DecidableEq I] (C : Code k I) (s : Finset I)
    (h : ∀ i ∉ s, ∃ m, Preserves C m ∧ m i ≠ 0 ∧ ∀ j ∈ s, m j = 0) :
    Preserves C (indicator k s) := by
  classical
  have hh (t : Finset I) : ∃ v, Preserves C v ∧ (∀ j ∈ s, v j = 1) ∧ (∀ i ∈ t, i ∉ s → v i = 0) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,fun w hw => by simpa using hw,fun _ _ => rfl,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨v,hv,hs,ht⟩ := ih
      by_cases hi : i ∈ s
      · refine ⟨v,hv,hs,?_⟩
        intro j hj hn
        exact ht j ((mem_insert.mp hj).resolve_left (fun he => hn (he.symm ▸ hi))) hn
      obtain ⟨m,hm,hne,hz⟩ := h i hi
      refine ⟨(1 - (m i)⁻¹ • m) * v,(hm.scale _).complement.product hv,?_,?_⟩
      · intro j hj
        simp [hs j hj,hz j hj]
      · intro j hj hn
        rcases mem_insert.mp hj with rfl|hj
        · simp [hne]
        · simp [ht j hj hn]
  obtain ⟨v,hv,hs,ht⟩ := hh univ
  have he : v = indicator k s := by
    funext j
    by_cases hj : j ∈ s
    · simpa [indicator,hj] using hs j hj
    · simpa [indicator,hj] using ht j (mem_univ _) hj
  rwa [← he]

end Lemmata.MatmulRank23.Binary.Code
