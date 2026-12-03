module

public import Lemmata.CommonInfoUDISJ.Proof.BinomialMode
public import Lemmata.CommonInfoUDISJ.Proof.Families

@[expose] public section

/-!
# Sets of a fixed size near `n / 4`

The mass of the sets with `k` elements is `C(n, 2k) / 2^n · C(2k, k) / 4^k`: the union of the row
set and the column set has `2k` elements, and it is split into two halves. The first factor is
at least `exp (-(4k - n)² / n) / (n + 1)` by the lower bound for binomial coefficients, and the
second is at least `1 / (2k + 1)`. This evaluates the bounds for the sets of a fixed size for
every `k ≤ n / 2`; they are of interest for `k` near `n / 4`.
-/

namespace Lemmata.CommonInfoUDISJ

open Lemmata.ExtendedFormulations Real
open scoped Pointwise

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The mass of the sets of a fixed size, a lower bound.** For `2k ≤ n` the mass of the sets
with `k` elements is at least `exp (-(4k - n)² / n) / ((n + 1) (2k + 1))`. -/
theorem exp_le_mul_udisjMass (k : ℕ) (hk : 2 * k ≤ Fintype.card α) :
    exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) ≤
      ((Fintype.card α + 1) * (2 * k + 1) : ℝ) *
        udisjMass (Finset.powersetCard k (Finset.univ : Finset α))
          (Finset.powersetCard k Finset.univ) := by
  rw [udisjMass_powersetCard]
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card α := ⟨_, rfl⟩
  rw [← hn] at hk ⊢
  have h1 : n.choose (2 * k) * (2 * k).choose k = n.choose k * (n - k).choose k := by
    have := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
    rw [show 2 * k - k = k by omega] at this
    exact this
  have h2 := two_pow_mul_exp_le_choose (n := n) (m := 2 * k) hk
  have h3 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h3
  have h3' : (4 : ℝ) ^ k ≤ (2 * k + 1) * ((2 * k).choose k : ℝ) := by exact_mod_cast h3
  have h1' : (n.choose k : ℝ) * ((n - k).choose k : ℝ) =
      (n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) := by exact_mod_cast h1.symm
  have e : (2 * ((2 * k : ℕ) : ℝ) - n) = 4 * (k : ℝ) - n := by
    push_cast
    ring
  rw [e] at h2
  have hpow : (2 : ℝ) ^ n * 4 ^ k * (1 / 2) ^ (n + k + k) = 1 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, one_div, inv_pow,
      show n + 2 * k = n + k + k by ring]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨E, hE⟩ : ∃ E, E = exp (-((4 * (k : ℝ) - n) ^ 2 / n)) := ⟨_, rfl⟩
  rw [← hE] at h2 ⊢
  have hE0 : 0 < E := hE ▸ exp_pos _
  calc E = (2 ^ n * E) * 4 ^ k * (1 / 2) ^ (n + k + k) := by linear_combination (-E) * hpow
    _ ≤ ((n + 1) * (n.choose (2 * k) : ℝ)) * ((2 * k + 1) * ((2 * k).choose k : ℝ)) *
          (1 / 2) ^ (n + k + k) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul h2 h3' (by positivity) (by positivity)) (by positivity)
    _ = ((n + 1) * (2 * k + 1) : ℝ) *
          (n.choose k * ((n - k).choose k * (1 / 2) ^ (n + k + k))) := by
        linear_combination (-(((n : ℝ) + 1) * (2 * k + 1) * (1 / 2) ^ (n + k + k))) * h1'

/-- The mass after the removal of sets of a fixed size, with the lower bound for the mass. -/
theorem udisjMass_ge_of_fixedSize_exp (k : ℕ) (hk : 2 * k ≤ Fintype.card α)
    (𝒜 ℬ : Finset (Finset α)) (h𝒜 : 𝒜 ⊆ Finset.powersetCard k Finset.univ)
    (hℬ : ℬ ⊆ Finset.powersetCard k Finset.univ) (δr δc : ℝ)
    (hr : ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose k) (hδ : 0 ≤ 1 - δr - δc) :
    (1 - δr - δc) * (exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
      ((Fintype.card α + 1) * (2 * k + 1))) ≤ udisjMass 𝒜 ℬ := by
  have h1 := udisjMass_ge_of_fixedSize k 𝒜 ℬ h𝒜 hℬ δr δc hr hc
  have h2 := exp_le_mul_udisjMass (α := α) k hk
  rw [udisjMass_powersetCard] at h2
  have hc0 : (0 : ℝ) < (Fintype.card α + 1) * (2 * k + 1) := by positivity
  have h3 : exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
      ((Fintype.card α + 1) * (2 * k + 1)) ≤ (Fintype.card α).choose k *
        ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k)) := by
    rw [div_le_iff₀ hc0]
    linarith
  exact (mul_le_mul_of_nonneg_left h3 hδ).trans h1

namespace Proof

/-- **Lemma 5.8**, with an explicit error term for every `k ≤ n / 2`. -/
theorem commonInfo_nearQuarter (k : ℕ) (hk : 2 * k ≤ Fintype.card α)
    (M : Matrix (Finset.powersetCard k (Finset.univ : Finset α))
      (Finset.powersetCard k (Finset.univ : Finset α)) ℝ) (ε : ℝ) (hε1 : ε ≤ 1)
    (hM0 : ∀ a b, 0 ≤ M a b) (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = 1)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) :
    log 2 * ε * Fintype.card α / 8 - ((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α +
        log ((Fintype.card α + 1) * (2 * k + 1))) ≤
      commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val := by
  have h := commonInfo_fixedSize k hk M ε hε1 hM0 h0 h1
  have hq := exp_le_mul_udisjMass (α := α) k hk
  rw [udisjMass_powersetCard] at hq
  have hc : (0 : ℝ) < (Fintype.card α + 1) * (2 * k + 1) := by positivity
  have hm : (0 : ℝ) < (Fintype.card α).choose k *
      ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k)) := by
    by_contra hneg
    have h2 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hneg)
    linarith [exp_pos (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α))]
  have h3 : -((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α) ≤
      log ((Fintype.card α + 1) * (2 * k + 1)) + log ((Fintype.card α).choose k *
        ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k))) := by
    rw [← log_mul hc.ne' hm.ne', le_log_iff_exp_le (mul_pos hc hm)]
    exact hq
  linarith

/-- **Corollary 5.10**, with an explicit bound for every `k ≤ n / 2`. -/
theorem removal_nearQuarter (k : ℕ) (hk : 2 * k ≤ Fintype.card α) (𝒜 ℬ : Finset (Finset α))
    (h𝒜 : 𝒜 ⊆ Finset.powersetCard k Finset.univ) (hℬ : ℬ ⊆ Finset.powersetCard k Finset.univ)
    (M : Matrix 𝒜 ℬ ℝ) (ρ δr δc : ℝ) (hρ : 1 ≤ ρ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = ρ)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1)
    (hr : ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose k) (r : ℕ) (hrank : nonnegRank M ≤ r) :
    (1 - δr - δc) * (exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
      ((Fintype.card α + 1) * (2 * k + 1))) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r := by
  rcases le_or_gt 0 (1 - δr - δc) with hδ | hδ
  · exact (mul_le_mul_of_nonneg_right
      (udisjMass_ge_of_fixedSize_exp k hk 𝒜 ℬ h𝒜 hℬ δr δc hr hc hδ)
      (rpow_nonneg zero_le_two _)).trans (nonnegRank_submatrix 𝒜 ℬ M ρ hρ hM0 h0 h1 r hrank)
  · have h2 : (1 - δr - δc) * (exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
        ((Fintype.card α + 1) * (2 * k + 1))) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hδ.le (by positivity)) (rpow_nonneg zero_le_two _)
    exact h2.trans (Nat.cast_nonneg r)

/-- **Corollary 5.13**, with an explicit bound for every `j ≤ n / 2`. -/
theorem xc_cor_removal_nearQuarter (j : ℕ) (hj : 2 * j ≤ Fintype.card α)
    (𝒜 ℬ : Finset (Finset α)) (h𝒜 : 𝒜 ⊆ Finset.powersetCard j Finset.univ)
    (hℬ : ℬ ⊆ Finset.powersetCard j Finset.univ) (ρ δr δc : ℝ) (hρ : 1 ≤ ρ)
    (hr : ((Finset.powersetCard j (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose j)
    (hc : ((Finset.powersetCard j (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose j) (k : ℕ)
    (hk : (k : ℝ) + 1 < (1 - δr - δc) *
      (exp (-((4 * (j : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
        ((Fintype.card α + 1) * (2 * j + 1))) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ))) :
    (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜) := by
  rcases le_or_gt 0 (1 - δr - δc) with hδ | hδ
  · exact xc_cor_families_of_le 𝒜 ℬ ρ hρ
      (udisjMass_ge_of_fixedSize_exp j hj 𝒜 ℬ h𝒜 hℬ δr δc hr hc hδ) k hk
  · exfalso
    have h2 : (1 - δr - δc) * (exp (-((4 * (j : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
        ((Fintype.card α + 1) * (2 * j + 1))) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hδ.le (by positivity)) (rpow_nonneg zero_le_two _)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- **Corollary 5.11**, with an explicit bound for every `j ≤ n / 2`. -/
theorem xc_cor_nearQuarter (j : ℕ) (hj : 2 * j ≤ Fintype.card α) (ρ : ℝ) (hρ : 1 ≤ ρ) (k : ℕ)
    (hk : (k : ℝ) + 1 < exp (-((4 * (j : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
      ((Fintype.card α + 1) * (2 * j + 1)) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ))) :
    (k : ℕ∞) < xcPair (corPolytopeOn (Finset.powersetCard j (Finset.univ : Finset α)))
      (ρ • corRelaxationOn (Finset.powersetCard j (Finset.univ : Finset α))) := by
  refine xc_cor_removal_nearQuarter j hj _ _ subset_rfl subset_rfl ρ 0 0 hρ (by simp) (by simp)
    k ?_
  rw [sub_zero, sub_zero, one_mul]
  exact hk

end Proof

end Lemmata.CommonInfoUDISJ
