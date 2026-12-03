module

public import Lemmata.CommonInformationHsb.CommonInformation
public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Lemmata.CommonInformationHsb

open scoped BigOperators
open Lemmata.ExtendedFormulations

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Every finite nonnegative factorization bounds genuine common information. -/
theorem commonInformationNat_le_log_factor_count {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (hmass : 0 < matrixMass M) :
    commonInformationNat M ≤ Real.log k := by
  have hp := isProbability_normalize F.nonneg hmass
  have hne : Nonempty (I × J) := hp.nonempty
  let : Nonempty I := ⟨(Classical.choice hne).1⟩
  let : Nonempty J := ⟨(Classical.choice hne).2⟩
  let s := factorSeed F hmass
  exact (commonInformationNat_le_cost s).trans
    (s.cost_le_entropy_weight.trans (by simpa using entropy_le_log_card s.weight_prob))

omit [Fintype I] in
/-- Finite nonnegative matrices always have a finite factorization (one per column). -/
theorem finite_nonnegativeFactorization {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    Nonempty (NonnegativeFactorization M (Fintype.card J)) := by
  classical
  refine ⟨{
    left := fun z i => M i ((Fintype.equivFin J).symm z)
    right := fun z j => if j = (Fintype.equivFin J).symm z then 1 else 0
    left_nonneg := fun z i => hM i _
    right_nonneg := fun z j => by split_ifs <;> norm_num
    reconstruct := ?_ }⟩
  intro i j
  rw [(Fintype.equivFin J).symm.sum_comp
    (fun x => M i x * (if j = x then 1 else 0))]
  simp [mul_ite]

omit [Fintype I] in
/-- The published nonnegative rank is attained, rather than merely an infimum. -/
theorem nonnegativeRank_attained {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∃ k : ℕ, nonnegativeRank M = k ∧ Nonempty (NonnegativeFactorization M k) := by
  obtain ⟨F⟩ := finite_nonnegativeFactorization hM
  exact exists_minimal_factorization F

/-- In particular, common information is bounded by the logarithm of nonnegative rank. -/
theorem commonInformationNat_le_log_nonnegativeRank {M : I → J → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hmass : 0 < matrixMass M) {k : ℕ}
    (hk : nonnegativeRank M = k) : commonInformationNat M ≤ Real.log k := by
  obtain ⟨r, hr, ⟨F⟩⟩ := nonnegativeRank_attained hM
  have he : r = k := by exact_mod_cast hr.symm.trans hk
  subst r
  exact commonInformationNat_le_log_factor_count F hmass

end Lemmata.CommonInformationHsb
