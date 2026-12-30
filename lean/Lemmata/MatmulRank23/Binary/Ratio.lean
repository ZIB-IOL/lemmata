module

public import Lemmata.MatmulRank23.Binary.Selectors

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I] {M D : Code k I}
    {u : I → k} (hu : u ∈ M) (hn : ∀ i, u i ≠ 0)
    (hd : finrank k (M * D) = finrank k D)

include hu hn hd

theorem ratio {m : I → k} (hm : m ∈ M) : Preserves D (m / u) ∧ Preserves (M * D) (m / u) := by
  constructor
  · intro w hw
    obtain ⟨z,hz,he⟩ := saturated hu hn hd _ (Submodule.mul_mem_mul hm hw)
    have hh : m / u * w = z := by
      funext i
      rw [Pi.mul_apply,Pi.div_apply,div_mul_eq_mul_div,div_eq_iff (hn i),mul_comm (z i)]
      exact congrFun he.symm i
    rwa [hh]
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := saturated hu hn hd _ hw
    have hh : m / u * (u * z) = m * z := by
      funext i
      simp only [Pi.mul_apply,Pi.div_apply,← mul_assoc,div_mul_cancel₀ _ (hn i)]
    rw [hh]
    exact Submodule.mul_mem_mul hm hz

theorem ratio_cut [DecidableEq I] (s : Finset I)
    (h : ∀ i ∉ s, ∃ m ∈ M, m i ≠ 0 ∧ ∀ j ∈ s, m j = 0) :
    Preserves D (indicator k s) ∧ Preserves (M * D) (indicator k s) := by
  constructor
  all_goals
    apply selector
    intro i hi
    obtain ⟨m,hm,hm',hz⟩ := h i hi
    refine ⟨m / u,?_,div_ne_zero hm' (hn i),fun j hj => by simp [hz j hj]⟩
    first | exact (ratio hu hn hd hm).1 | exact (ratio hu hn hd hm).2

omit hu hn hd in
theorem by_pieces [DecidableEq I] {C E : Code k I}
    (h : ∀ i : I, ∃ s : Finset I, i ∈ s ∧ Preserves C (indicator k s) ∧
      ∀ w ∈ C, (∀ j ∉ s, w j = 0) → w ∈ E) :
    C ≤ E := by
  classical
  suffices hh : ∀ t : Finset I, ∀ w ∈ C, (∀ j ∉ t, w j = 0) → w ∈ E from
    fun w hw => hh univ w hw (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro w _ hw
    rw [show w = 0 from funext (fun j => hw j (by simp))]
    exact E.zero_mem
  | @insert i t _ ih =>
    intro w hw hz
    obtain ⟨s,hi,hp,he⟩ := h i
    have hs := he _ (hp w hw) (fun j hj => by simp [indicator,hj])
    have ht := ih _ (C.sub_mem hw (hp w hw)) (by
      intro j hj
      by_cases he' : j = i
      · simp [he',indicator,hi]
      · simp [hz j (by simp [he',hj])])
    simpa using E.add_mem ht hs

end Lemmata.MatmulRank23.Binary.Code
