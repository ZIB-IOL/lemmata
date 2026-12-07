module

public import Lemmata.GF128Rank.RankTwoFactors

@[expose] public section

namespace Lemmata.GF128Rank.RankDropGeometry

open Module Submodule LinearMap

private theorem eq_rankDrop_add (T A : Operator) :
    T = A + (T + A) := by
  rw [← add_assoc, add_comm A T, add_assoc, ← two_smul F₂ A,
    CharTwo.two_eq_zero (R := F₂), zero_smul, add_zero]

theorem rankDrop_image_meets (T A : Operator)
    (hB : finrank F₂ (range (T + A)) < finrank F₂ (range T)) :
    (range A ⊓ range T : Submodule F₂ GF128) ≠ ⊥ := by
  intro hbot
  have he : range A ⊔ range (T + A) = range A ⊔ range T := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · exact (range_add_le _ _).trans (by rw [sup_comm])
    · conv_lhs => rw [eq_rankDrop_add T A]
      exact range_add_le _ _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (range A) (range T)
  rw [hbot, finrank_bot, Nat.add_zero, ← he] at hsum
  have hle := finrank_add_le_finrank_add_finrank (range A) (range (T + A))
  omega

theorem rankDropTwo_image_or_kernel (T A : Operator)
    (hA : finrank F₂ (range A) = 2)
    (hB : finrank F₂ (range (T + A)) < finrank F₂ (range T)) :
    range A ≤ range T ∨ ker T ≤ ker A := by
  by_cases h : range A ≤ range T
  · exact Or.inl h
  · right
    let B := T + A
    have hsum : T = A + B := eq_rankDrop_add T A
    have hJ : range T ≤ range A ⊔ range B := by
      conv_lhs => rw [hsum]
      exact range_add_le _ _
    have hstrict : range T < range A ⊔ range B :=
      lt_of_le_not_ge hJ (fun hh => h (le_sup_left.trans hh))
    have hrank := Submodule.finrank_lt_finrank_of_lt hstrict
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (range A) (range B)
    change finrank F₂ (range B) < finrank F₂ (range T) at hB
    have hdis : (range A ⊓ range B : Submodule F₂ GF128) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    intro x hx
    have hz : A x + B x = 0 := by
      have hh := LinearMap.mem_ker.mp hx
      rwa [hsum, LinearMap.add_apply] at hh
    have hx' : A x = B x := by rwa [← CharTwo.sub_eq_add, sub_eq_zero] at hz
    apply LinearMap.mem_ker.mpr
    have hm : A x ∈ (range A ⊓ range B : Submodule F₂ GF128) := ⟨⟨x,rfl⟩,⟨x,hx'.symm⟩⟩
    rwa [hdis, Submodule.mem_bot] at hm

end Lemmata.GF128Rank.RankDropGeometry
