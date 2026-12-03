module

public import Lemmata.AverageCaseSTAB.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.Distributions.SetBernoulli

@[expose] public section

/-!
# Random subsets of a finite set

The random subset of a finite set `U` that contains every element with probability `p`,
independently, gives a set `T` the probability `p ^ |T| (1 - p) ^ (|U| - |T|)`. The subsets that
avoid a given set `B` have total probability `(1 - p) ^ |B|`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {U : Type*} [Fintype U]

/-- The probability of a subset in the random subset with element probability `p`. -/
noncomputable def familyWeight (p : ℝ) (T : Finset U) : ℝ :=
  p ^ T.card * (1 - p) ^ (Fintype.card U - T.card)

theorem familyWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : Finset U) :
    0 ≤ familyWeight p T :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

open Classical in
/-- **The probability of avoiding a set.** -/
theorem sum_familyWeight_disjoint (p : ℝ) (B : Finset U) :
    ∑ T : Finset U with Disjoint T B, familyWeight p T = (1 - p) ^ B.card := by
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) Bᶜ
  rw [add_sub_cancel, one_pow] at h
  have hfil : (univ.filter fun T : Finset U => Disjoint T B) = Bᶜ.powerset := by
    ext T
    simp [Finset.subset_compl_iff_disjoint_right]
  rw [hfil]
  refine Eq.trans ?_ ((Finset.mul_sum _ _ _).symm.trans
    (by rw [h, mul_one] : (1 - p) ^ B.card *
      ∑ T ∈ Bᶜ.powerset, p ^ T.card * (1 - p) ^ (Bᶜ.card - T.card) = (1 - p) ^ B.card))
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTB := Finset.card_le_card (Finset.mem_powerset.mp hT)
  have hc := Finset.card_compl B
  have hB := Finset.card_le_univ B
  have e : Fintype.card U - T.card = B.card + (Bᶜ.card - T.card) := by omega
  rw [familyWeight, e, pow_add]
  ring

open Classical in
/-- The probability of a set of subsets is at most the sum of the weights of its elements. -/
theorem setBernoulli_real_le (p : unitInterval) (𝒮 : Set (Set U)) :
    (ProbabilityTheory.setBernoulli (Set.univ : Set U) p).real 𝒮 ≤
      ∑ T ∈ (univ : Finset (Finset U)).filter (fun T : Finset U => (↑T : Set U) ∈ 𝒮),
        familyWeight (p : ℝ) T := by
  have h𝒮 : 𝒮 = ⋃ T ∈ (univ.filter fun T : Finset U => (T : Set U) ∈ 𝒮), {(T : Set U)} := by
    ext A
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · intro hA
      exact ⟨A.toFinset, by simpa using hA, by simp⟩
    · rintro ⟨T, hT, rfl⟩
      exact hT
  conv_lhs => rw [h𝒮]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [ProbabilityTheory.setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ,
    familyWeight, Set.ncard_coe_finset, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Set.ncard_coe_finset]

end Lemmata.AverageCaseSTAB
