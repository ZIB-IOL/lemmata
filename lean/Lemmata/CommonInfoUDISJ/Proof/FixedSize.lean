module

public import Lemmata.CommonInfoUDISJ.Proof.Mass
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# The mass of the sets of a fixed size

Under the condition of unique disjointness, the probability that the row set and the column set
both have `k` elements is `C(n, k) · C(n - k, k) / 2^(n + 2k)`. For `n = 4k` this is at least
`1 / ((n + 1) (n / 2 + 1))`. If a fraction of the row sets and a fraction of the column sets of
this size are removed, the mass decreases by at most these fractions.
-/

namespace Lemmata.CommonInfoUDISJ

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The probabilities of the pairs of a row set with `k` elements and the column sets with `j`
elements add up to `C(n - k, j) / 2^(n + k + j)`. -/
theorem sum_pair_weight_powersetCard {k : ℕ} {a : Finset α} (ha : a.card = k) (j : ℕ) :
    ∑ b ∈ Finset.powersetCard j Finset.univ,
        (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0) =
      (Fintype.card α - k).choose j * (1 / 2) ^ (Fintype.card α + k + j) := by
  have e : ∀ b ∈ Finset.powersetCard j (Finset.univ : Finset α),
      (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0) =
        if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + k + j) else 0 := fun b hb => by
    rw [ha, (Finset.mem_powersetCard.mp hb).2]
  have hf : ((Finset.powersetCard j (Finset.univ : Finset α)).filter fun b => Disjoint a b) =
      Finset.powersetCard j aᶜ := by
    ext b
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard,
      Finset.subset_compl_iff_disjoint_left]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Finset.subset_univ _, h2⟩, h1⟩
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter, hf, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_compl, ha, nsmul_eq_mul]

/-- The same for a column set with `k` elements and the row sets with `j` elements. -/
theorem sum_pair_weight_powersetCard_left {k : ℕ} {b : Finset α} (hb : b.card = k) (j : ℕ) :
    ∑ a ∈ Finset.powersetCard j Finset.univ,
        (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0) =
      (Fintype.card α - k).choose j * (1 / 2) ^ (Fintype.card α + k + j) := by
  rw [← sum_pair_weight_powersetCard hb j]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Disjoint a b
  · rw [ite_eq_left h, ite_eq_left h.symm]
    congr 1
    omega
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

/-- **The mass of the sets of size `k`.** -/
theorem udisjMass_powersetCard (k : ℕ) :
    udisjMass (Finset.powersetCard k (Finset.univ : Finset α))
        (Finset.powersetCard k Finset.univ) =
      (Fintype.card α).choose k * ((Fintype.card α - k).choose k *
        (1 / 2) ^ (Fintype.card α + k + k)) := by
  rw [udisjMass, Finset.sum_congr rfl fun a ha =>
    sum_pair_weight_powersetCard (Finset.mem_powersetCard.mp ha).2 k, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- **The mass after the removal of sets of a fixed size.** Let `𝒜` and `ℬ` be families of sets
with `k` elements in which at most a `δr`-fraction and a `δc`-fraction of all such sets are
missing. Then their mass is at least `1 - δr - δc` times the mass of all sets with `k`
elements. -/
theorem udisjMass_ge_of_fixedSize (k : ℕ) (𝒜 ℬ : Finset (Finset α))
    (h𝒜 : 𝒜 ⊆ Finset.powersetCard k Finset.univ) (hℬ : ℬ ⊆ Finset.powersetCard k Finset.univ)
    (δr δc : ℝ)
    (hr : ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose k) :
    (1 - δr - δc) * ((Fintype.card α).choose k * ((Fintype.card α - k).choose k *
        (1 / 2) ^ (Fintype.card α + k + k))) ≤ udisjMass 𝒜 ℬ := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Fintype.card α - k).choose k *
      (1 / 2) ^ (Fintype.card α + k + k) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  obtain ⟨w, hw⟩ : ∃ w : Finset α → Finset α → ℝ, w = fun a b =>
      if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0 := ⟨_, rfl⟩
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => by
    rw [hw]
    simp only
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Finset (Finset α), 𝒦 = Finset.powersetCard k Finset.univ := ⟨_, rfl⟩
  rw [← h𝒦] at h𝒜 hℬ hr hc
  have hrow : ∀ a ∈ 𝒦, ∑ b ∈ 𝒦, w a b = q := fun a ha => by
    rw [hw, h𝒦, hq]
    rw [h𝒦] at ha
    exact sum_pair_weight_powersetCard (Finset.mem_powersetCard.mp ha).2 k
  have hcol : ∀ b ∈ 𝒦, ∑ a ∈ 𝒦, w a b = q := fun b hb => by
    rw [hw, h𝒦, hq]
    rw [h𝒦] at hb
    exact sum_pair_weight_powersetCard_left (Finset.mem_powersetCard.mp hb).2 k
  -- the mass in terms of the missing column sets
  have h1 : udisjMass 𝒜 ℬ = ∑ a ∈ 𝒜, ∑ b ∈ 𝒦, w a b - ∑ a ∈ 𝒜, ∑ b ∈ 𝒦 \ ℬ, w a b := by
    rw [udisjMass, ← Finset.sum_sub_distrib, hw]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sdiff hℬ]
    ring
  have h2 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒦, w a b = 𝒜.card * q := by
    rw [Finset.sum_congr rfl fun a ha => hrow a (h𝒜 ha), Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒦 \ ℬ, w a b ≤ (𝒦 \ ℬ).card * q := by
    rw [Finset.sum_comm]
    have h4 : ∀ b ∈ 𝒦 \ ℬ, ∑ a ∈ 𝒜, w a b ≤ q := fun b hb => by
      rw [← hcol b (Finset.mem_sdiff.mp hb).1]
      exact Finset.sum_le_sum_of_subset_of_nonneg h𝒜 fun a _ _ => hw0 a b
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h5 : ((𝒦 \ 𝒜).card : ℝ) + 𝒜.card = (Fintype.card α).choose k := by
    have := Finset.card_sdiff_add_card_eq_card h𝒜
    rw [h𝒦, Finset.card_powersetCard, Finset.card_univ] at this
    rw [h𝒦]
    exact_mod_cast this
  rw [h1, h2, ← hq]
  have h6 : (𝒦 \ ℬ).card * q ≤ δc * (Fintype.card α).choose k * q :=
    mul_le_mul_of_nonneg_right hc hq0
  have h7 : ((Fintype.card α).choose k - δr * (Fintype.card α).choose k) * q ≤ 𝒜.card * q :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  nlinarith

/-- **The mass of the sets of size `n / 4`.** For `n = 4k` the mass of the sets with `k`
elements is at least `1 / ((4k + 1) (2k + 1))`. -/
theorem one_le_mul_udisjMass_quarter (k : ℕ) (hn : Fintype.card α = 4 * k) :
    1 ≤ ((4 * k + 1) * (2 * k + 1) : ℝ) *
      udisjMass (Finset.powersetCard k (Finset.univ : Finset α))
        (Finset.powersetCard k Finset.univ) := by
  rw [udisjMass_powersetCard, hn]
  have h1 : (4 * k).choose (2 * k) * (2 * k).choose k =
      (4 * k).choose k * (4 * k - k).choose k := by
    have := Nat.choose_mul (n := 4 * k) (k := 2 * k) (s := k) (by omega)
    rw [show 2 * k - k = k by omega] at this
    exact this
  have h2 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 * k)
  have h3 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h2 h3
  have h4 : 4 ^ (2 * k) * 4 ^ k ≤
      (2 * (2 * k) + 1) * (2 * (2 * k)).choose (2 * k) * ((2 * k + 1) * (2 * k).choose k) :=
    Nat.mul_le_mul h2 h3
  have h5 : (4 : ℝ) ^ (2 * k) * 4 ^ k ≤
      (4 * k + 1) * (2 * k + 1) * (((4 * k).choose k : ℝ) * ((4 * k - k).choose k : ℝ)) := by
    have h6 : ((4 ^ (2 * k) * 4 ^ k : ℕ) : ℝ) ≤
        (((2 * (2 * k) + 1) * (2 * (2 * k)).choose (2 * k) *
          ((2 * k + 1) * (2 * k).choose k) : ℕ) : ℝ) := by exact_mod_cast h4
    have h7 : (2 * (2 * k)).choose (2 * k) * (2 * k).choose k =
        (4 * k).choose k * (4 * k - k).choose k := by
      rw [show 2 * (2 * k) = 4 * k by ring]
      exact h1
    have h8 : (((2 * (2 * k) + 1) * (2 * (2 * k)).choose (2 * k) *
        ((2 * k + 1) * (2 * k).choose k) : ℕ) : ℝ) =
          (4 * k + 1) * (2 * k + 1) * (((4 * k).choose k : ℝ) * ((4 * k - k).choose k : ℝ)) := by
      have h9 : (2 * (2 * k) + 1) * (2 * (2 * k)).choose (2 * k) *
          ((2 * k + 1) * (2 * k).choose k) =
            (4 * k + 1) * (2 * k + 1) * ((4 * k).choose k * (4 * k - k).choose k) := by
        rw [← h7]
        ring
      rw [h9]
      push_cast
      ring
    rw [h8] at h6
    exact_mod_cast h6
  have h6 : (4 : ℝ) ^ (2 * k) * 4 ^ k * (1 / 2) ^ (4 * k + k + k) = 1 := by
    rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, one_div, inv_pow,
      show 2 * (2 * k + k) = 4 * k + k + k by ring]
    exact mul_inv_cancel₀ (by positivity)
  have h7 : (0 : ℝ) ≤ (1 / 2) ^ (4 * k + k + k) := by positivity
  calc (1 : ℝ) = (4 : ℝ) ^ (2 * k) * 4 ^ k * (1 / 2) ^ (4 * k + k + k) := h6.symm
    _ ≤ (4 * k + 1) * (2 * k + 1) * (((4 * k).choose k : ℝ) * ((4 * k - k).choose k : ℝ)) *
        (1 / 2) ^ (4 * k + k + k) := mul_le_mul_of_nonneg_right h5 h7
    _ = _ := by ring

end Lemmata.CommonInfoUDISJ
