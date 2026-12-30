module

public import Lemmata.MatmulRank23.Binary.Physical

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

/-- An even pencil has total weight at least 26. The estimate extends to
higher dimensions, leaving room for words of weight seven in the odd coset. -/
theorem Packing.even_total {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V]
    {f : V →ₗ[F₂] Word} {F : Positions} (h : Packing f F 10)
    (hd : 2 ≤ Module.finrank F₂ V) :
    7 * Fintype.card V ≤ (∑ x, wt (f x)) + 2 := by
  have hh := h.deficit univ (mem_univ 0)
  rw [card_univ] at hh
  have hc : 4 ≤ Fintype.card V := by
    rw [binary_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  by_cases hz : ∃ z, wt (f z) = 6
  · obtain ⟨z,hz⟩ := hz
    have hu := h.six_count univ
    have hn : level f univ 8 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have := (h.with_six hz (mem_level.mp hx).2).2
      omega
    rw [hn, card_empty] at hh
    omega
  · push Not at hz
    have hn : level f univ 6 = ∅ := eq_empty_of_forall_notMem
      fun x hx => hz x (mem_level.mp hx).2
    rw [hn, card_empty] at hh
    have hu := h.few_eights (level f univ 8) (fun _ hx => (mem_level.mp hx).2) hz
    by_cases hd' : 3 ≤ Module.finrank F₂ V
    · have hl := pow_two_linear hd'
      rw [← binary_size] at hl
      have hc' : 8 ≤ Fintype.card V := by
        rw [binary_size]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hd'
      omega
    · omega

/-- Extend a weight estimate to a larger subspace, charging seven for
each additional word. -/
theorem extend_total (a : Labels) {T S : Space} [Fintype T] [Fintype S] (ht : T ≤ S)
    (he : ∀ x ∈ S, x ∉ T → 7 ≤ weight a x)
    (h : 7 * Fintype.card T ≤ (∑ x : T, weight a x) + 2) :
    7 * Fintype.card S ≤ (∑ x : S, weight a x) + 2 := by
  classical
  let i := Submodule.inclusion ht
  let u := univ.image i
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he)
  have hc : u.card = Fintype.card T := (card_image_of_injective _ hi).trans card_univ
  have hu : ∑ x ∈ u, weight a x.val = ∑ x : T, weight a x := by
    unfold u
    rw [sum_image hi.injOn]
    rfl
  have hl (x : S) (hx : x ∈ univ \ u) : 7 ≤ weight a x := by
    refine he x x.property ?_
    intro hxt
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨⟨x,hxt⟩,mem_univ _,Subtype.ext rfl⟩)
  have hh := sum_le_sum hl
  have hh' := Nat.add_le_add_right hh (∑ x ∈ u, weight a x.val)
  rw [sum_sdiff (subset_univ u), hu, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ u),
    hc, card_univ] at hh'
  omega

end Lemmata.MatmulRank23.Binary
