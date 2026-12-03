module

public import Lemmata.CommonInfoUDISJ.Proof.Coarsen
public import Lemmata.CommonInfoUDISJ.Proof.FixedSize

@[expose] public section

/-!
# The removal of rows and columns

The statements of Section 5 of the paper on submatrices of unique disjointness, from the bound
for arbitrary submatrices: the removal of a fraction of the rows and the columns of every size
(Corollary 5.7), the rows and columns of a fixed size (Lemma 5.8), the removal of a fraction of
the rows and columns of a fixed size (Corollary 5.10), and the average over a family of
submatrices (Corollary 5.3). A pair of families without a disjoint pair has at most `4^(n - 1)`
pairs (Observation 5.5).
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {α : Type*} [Fintype α] [DecidableEq α]

section Event

variable (𝒜 ℬ : Finset (Finset α))

/-- For families of sets of one size each, the information of a seed given the condition of
unique disjointness is at most its information given the event that the row and the column are
disjoint. -/
theorem seedInfo_udisj_le_disjoint {K : Type*} [Fintype K] {k₁ k₂ : ℕ}
    (h𝒜 : ∀ a ∈ 𝒜, a.card = k₁) (hℬ : ∀ b ∈ ℬ, b.card = k₂) (T : Matrix 𝒜 K ℝ)
    (U : Matrix K ℬ ℝ) (hT : ∀ a k, 0 ≤ T a k) (hU : ∀ k b, 0 ≤ U k b) :
    seedInfo (fun c => ((udisjCondition α c).submatrix Subtype.val Subtype.val :
        Matrix 𝒜 ℬ ℝ)) T U ≤
      seedInfo (fun u => ((disjointCondition α u).submatrix Subtype.val Subtype.val :
        Matrix 𝒜 ℬ ℝ)) T U := by
  have h1 := seedInfo_le_sum_condition
    (fun c => ((udisjCondition α c).submatrix Subtype.val Subtype.val : Matrix 𝒜 ℬ ℝ))
    (fun c a b => udisjCondition_nonneg c a.1 b.1) T U hT hU
  have hsum : (fun _ : Unit => (fun (a : 𝒜) (b : ℬ) =>
      ∑ c, ((udisjCondition α c).submatrix Subtype.val Subtype.val : Matrix 𝒜 ℬ ℝ) a b :
        Matrix 𝒜 ℬ ℝ)) = ((2 : ℝ) ^ (Fintype.card α - k₁ - k₂)) •
          fun u => ((disjointCondition α u).submatrix Subtype.val Subtype.val :
            Matrix 𝒜 ℬ ℝ) := by
    funext u a b
    simp only [Matrix.submatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_udisjCondition, h𝒜 a.1 a.2, hℬ b.1 b.2, disjointCondition]
    split_ifs <;> simp
  rw [hsum] at h1
  have h2 : seedInfo (((2 : ℝ) ^ (Fintype.card α - k₁ - k₂)) •
      fun u => ((disjointCondition α u).submatrix Subtype.val Subtype.val : Matrix 𝒜 ℬ ℝ)) T U =
        seedInfo (fun u => ((disjointCondition α u).submatrix Subtype.val Subtype.val :
          Matrix 𝒜 ℬ ℝ)) T U := by
    unfold seedInfo
    rw [seedLaw_smul_condition _ _ _ (by positivity)]
  rw [h2] at h1
  exact h1

/-- For families of sets of one size each, the common information given the event that the row
and the column are disjoint is at least the common information given the condition of unique
disjointness. -/
theorem commonInfoGiven_udisj_le_disjoint {k₁ k₂ : ℕ} (h𝒜 : ∀ a ∈ 𝒜, a.card = k₁)
    (hℬ : ∀ b ∈ ℬ, b.card = k₂) (M : Matrix 𝒜 ℬ ℝ) (hM0 : ∀ a b, 0 ≤ M a b) :
    commonInfoGiven M (fun c => (udisjCondition α c).submatrix Subtype.val Subtype.val) ≤
      commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val := by
  refine le_commonInfoGiven hM0 fun k T U h => ?_
  have h1 : commonInfoGiven M (fun c => ((udisjCondition α c).submatrix Subtype.val
      Subtype.val : Matrix 𝒜 ℬ ℝ)) ≤ seedInfo (fun c => ((udisjCondition α c).submatrix
        Subtype.val Subtype.val : Matrix 𝒜 ℬ ℝ)) T U :=
    commonInfoGiven_le (fun c a b => udisjCondition_nonneg c a.1 b.1) h
  exact h1.trans (seedInfo_udisj_le_disjoint 𝒜 ℬ h𝒜 hℬ T U h.1 h.2.1)

end Event

/-- A sum over a finite set as a sum over all elements. -/
theorem sum_mem_eq_sum_ite {β : Type*} [Fintype β] [DecidableEq β] (s : Finset β) (g : β → ℝ) :
    ∑ b ∈ s, g b = ∑ b, if b ∈ s then g b else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

namespace Proof

/-- **Lemma 5.8.** The common information of a matrix with the pattern of unique disjointness
on the sets with `k` elements, given the event that the row and the column are disjoint. -/
theorem commonInfo_fixedSize (k : ℕ) (hk : 2 * k ≤ Fintype.card α)
    (M : Matrix (Finset.powersetCard k (Finset.univ : Finset α))
      (Finset.powersetCard k (Finset.univ : Finset α)) ℝ) (ε : ℝ) (hε1 : ε ≤ 1)
    (hM0 : ∀ a b, 0 ≤ M a b) (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = 1)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) :
    log 2 * ε * Fintype.card α / 8 + log ((Fintype.card α).choose k *
        ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k))) ≤
      commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val := by
  have hpos : (0 : ℝ) < (Fintype.card α).choose k *
      ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k)) := by
    have h2 : 0 < (Fintype.card α).choose k := Nat.choose_pos (by omega)
    have h3 : 0 < (Fintype.card α - k).choose k := Nat.choose_pos (by omega)
    positivity
  have hmass := udisjMass_powersetCard (α := α) k
  have hci := commonInfo_submatrix _ _ M ε hε1 hM0 h0 h1 (by rw [hmass]; exact hpos)
  rw [hmass] at hci
  exact hci.trans (commonInfoGiven_udisj_le_disjoint _ _
    (fun a ha => (Finset.mem_powersetCard.mp ha).2)
    (fun b hb => (Finset.mem_powersetCard.mp hb).2) M hM0)

/-- **Lemma 5.8** for `n = 4k`. -/
theorem commonInfo_quarter (k : ℕ) (hn : Fintype.card α = 4 * k)
    (M : Matrix (Finset.powersetCard k (Finset.univ : Finset α))
      (Finset.powersetCard k (Finset.univ : Finset α)) ℝ) (ε : ℝ) (hε1 : ε ≤ 1)
    (hM0 : ∀ a b, 0 ≤ M a b) (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = 1)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) :
    log 2 * ε * Fintype.card α / 8 - log ((4 * k + 1) * (2 * k + 1)) ≤
      commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val := by
  have h := commonInfo_fixedSize k (by omega) M ε hε1 hM0 h0 h1
  have hq := one_le_mul_udisjMass_quarter (α := α) k hn
  rw [udisjMass_powersetCard] at hq
  have hc : (0 : ℝ) < (4 * k + 1) * (2 * k + 1) := by positivity
  have hm : (0 : ℝ) < (Fintype.card α).choose k *
      ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k)) := by
    by_contra hneg
    have h2 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hneg)
    linarith
  have h3 : -log ((4 * k + 1) * (2 * k + 1) : ℝ) ≤ log ((Fintype.card α).choose k *
      ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k))) := by
    rw [← log_inv, log_le_log_iff (inv_pos.mpr hc) hm, inv_le_iff_one_le_mul₀ hc, mul_comm]
    exact hq
  linarith

/-- **Corollary 5.7**, with the factor `1 - δr - δc`. -/
theorem removal_homogeneous (𝒜 ℬ : Finset (Finset α)) (M : Matrix 𝒜 ℬ ℝ) (ρ δr δc : ℝ)
    (hρ : 1 ≤ ρ) (hM0 : ∀ a b, 0 ≤ M a b) (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = ρ)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1)
    (hr : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) (r : ℕ) (hrank : nonnegRank M ≤ r) :
    (1 - δr - δc) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r :=
  (mul_le_mul_of_nonneg_right (udisjMass_ge_of_homogeneous 𝒜 ℬ δr δc hr hc)
    (rpow_nonneg zero_le_two _)).trans (nonnegRank_submatrix 𝒜 ℬ M ρ hρ hM0 h0 h1 r hrank)

/-- The empty set belongs to a family in which less than all sets of every size are missing. -/
theorem empty_mem_of_homogeneous (𝒜 : Finset (Finset α)) {δ : ℝ} (hδ : δ < 1)
    (hr : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δ * (Fintype.card α).choose k) : ∅ ∈ 𝒜 := by
  by_contra hne
  have h1 := hr 0
  rw [Nat.choose_zero_right, Nat.cast_one, mul_one] at h1
  have h2 : 1 ≤ (Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = 0).card :=
    Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Finset.card_empty⟩⟩
  have h3 : (1 : ℝ) ≤ (Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = 0).card := by
    exact_mod_cast h2
  linarith

/-- **Corollary 5.7**, as printed. -/
theorem removal_homogeneous_printed (𝒜 ℬ : Finset (Finset α)) (M : Matrix 𝒜 ℬ ℝ)
    (ρ δr δc : ℝ) (hρ : 1 ≤ ρ) (hδr0 : 0 ≤ δr) (hδr1 : δr < 1) (hδc0 : 0 ≤ δc) (hδc1 : δc < 1)
    (hM0 : ∀ a b, 0 ≤ M a b) (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = ρ)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1)
    (hr : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) (r : ℕ) (hrank : nonnegRank M ≤ r) :
    (2 : ℝ) ^ ((1 / (8 * ρ) - (δr + δc)) * Fintype.card α) / 3 ≤ r := by
  have hρ0 : 0 < ρ := by linarith
  have hn0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  -- the rank is at least one
  have hr1 : (1 : ℝ) ≤ r := by
    have ha := empty_mem_of_homogeneous 𝒜 hδr1 hr
    have hb := empty_mem_of_homogeneous ℬ hδc1 hc
    have h1' : 1 ≤ r := by
      by_contra hlt
      have hr0 : r = 0 := by omega
      subst hr0
      have hz : nonnegRank M = 0 := le_antisymm (by simpa using hrank) zero_le
      have hM : M = 0 := (nonnegRank_small M).1.mp hz
      have h00 := h0 ⟨∅, ha⟩ ⟨∅, hb⟩ (Finset.disjoint_empty_left _)
      rw [hM] at h00
      simp only [Matrix.zero_apply] at h00
      linarith
    exact_mod_cast h1'
  by_cases hsum : δr + δc ≤ 2 / 3
  · have hstrong := removal_homogeneous 𝒜 ℬ M ρ δr δc hρ hM0 h0 h1 hr hc r hrank
    have h2 : (2 : ℝ) ^ ((1 / (8 * ρ) - (δr + δc)) * Fintype.card α) ≤
        2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) := by
      refine rpow_le_rpow_of_exponent_le one_le_two ?_
      have e : (Fintype.card α : ℝ) / (8 * ρ) = 1 / (8 * ρ) * Fintype.card α := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hn0
    have h3 : (0 : ℝ) < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) := rpow_pos_of_pos two_pos _
    nlinarith
  · have hexp : (1 / (8 * ρ) - (δr + δc)) * Fintype.card α ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hn0
      have h4 : 1 / (8 * ρ) ≤ 1 / 8 := by
        rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
        linarith
      linarith
    have h5 : (2 : ℝ) ^ ((1 / (8 * ρ) - (δr + δc)) * Fintype.card α) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos one_le_two hexp
    linarith

/-- **Corollary 5.10**, with the factor `1 - δr - δc`. -/
theorem removal_fixedSize (k : ℕ) (𝒜 ℬ : Finset (Finset α))
    (h𝒜 : 𝒜 ⊆ Finset.powersetCard k Finset.univ) (hℬ : ℬ ⊆ Finset.powersetCard k Finset.univ)
    (M : Matrix 𝒜 ℬ ℝ) (ρ δr δc : ℝ) (hρ : 1 ≤ ρ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = ρ)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1)
    (hr : ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose k) (r : ℕ) (hrank : nonnegRank M ≤ r) :
    (1 - δr - δc) * ((Fintype.card α).choose k * ((Fintype.card α - k).choose k *
        (1 / 2) ^ (Fintype.card α + k + k))) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r :=
  (mul_le_mul_of_nonneg_right (udisjMass_ge_of_fixedSize k 𝒜 ℬ h𝒜 hℬ δr δc hr hc)
    (rpow_nonneg zero_le_two _)).trans (nonnegRank_submatrix 𝒜 ℬ M ρ hρ hM0 h0 h1 r hrank)

/-- **Corollary 5.3**, for the average over a family of submatrices. -/
theorem random_submatrices {ι : Type*} [Fintype ι] (𝒜 ℬ : ι → Finset (Finset α))
    (M : ∀ i, Matrix (𝒜 i) (ℬ i) ℝ) (ρ γ : ℝ) (r : ι → ℕ) (hρ : 1 ≤ ρ)
    (hM0 : ∀ i a b, 0 ≤ M i a b) (h0 : ∀ i a b, Disjoint a.1 b.1 → M i a b = ρ)
    (h1 : ∀ i a b, (a.1 ∩ b.1).card = 1 → M i a b = ρ - 1)
    (hγ : ∀ a b : Finset α, Disjoint a b →
      γ * Fintype.card ι ≤ ((Finset.univ.filter fun i => a ∈ 𝒜 i ∧ b ∈ ℬ i).card : ℝ))
    (hr : ∀ i, nonnegRank (M i) ≤ r i) :
    γ * Fintype.card ι * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ ∑ i, (r i : ℝ) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Finset α → Finset α → ℝ, w = fun a b =>
      if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0 := ⟨_, rfl⟩
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => by
    rw [hw]
    simp only
    split_ifs
    · positivity
    · exact le_rfl
  have hwtot : ∑ a, ∑ b, w a b = 1 := by
    have h := udisjMass_univ (α := α)
    unfold udisjMass at h
    rw [hw]
    exact h
  -- the masses add up to at least `γ |ι|`
  have hmass : ∀ i, udisjMass (𝒜 i) (ℬ i) =
      ∑ a, ∑ b, if a ∈ 𝒜 i ∧ b ∈ ℬ i then w a b else 0 := by
    intro i
    have e1 : udisjMass (𝒜 i) (ℬ i) = ∑ a ∈ 𝒜 i, ∑ b ∈ ℬ i, w a b := by rw [hw, udisjMass]
    rw [e1, sum_mem_eq_sum_ite]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ 𝒜 i
    · rw [ite_eq_left ha, sum_mem_eq_sum_ite]
      exact Finset.sum_congr rfl fun b _ => by simp only [ha, true_and]
    · rw [ite_eq_right ha]
      exact (Finset.sum_eq_zero fun b _ => by simp only [ha, false_and, ↓reduceIte]).symm
  have hsum : γ * Fintype.card ι ≤ ∑ i, udisjMass (𝒜 i) (ℬ i) := by
    rw [Finset.sum_congr rfl fun i _ => hmass i, Finset.sum_comm]
    have hab : ∀ a b : Finset α, γ * Fintype.card ι * w a b ≤
        ∑ i, if a ∈ 𝒜 i ∧ b ∈ ℬ i then w a b else 0 := by
      intro a b
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hd : Disjoint a b
      · exact mul_le_mul_of_nonneg_right (hγ a b hd) (hw0 a b)
      · have hz : w a b = 0 := by
          rw [hw]
          exact ite_eq_right hd
        rw [hz, mul_zero, mul_zero]
    calc γ * Fintype.card ι = γ * Fintype.card ι * ∑ a, ∑ b, w a b := by
          rw [hwtot, mul_one]
      _ = ∑ a, ∑ b, γ * Fintype.card ι * w a b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      _ ≤ ∑ a, ∑ i, ∑ b, if a ∈ 𝒜 i ∧ b ∈ ℬ i then w a b else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun b _ => hab a b
  have h2 : (0 : ℝ) ≤ 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) := rpow_nonneg zero_le_two _
  calc γ * Fintype.card ι * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤
        (∑ i, udisjMass (𝒜 i) (ℬ i)) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) :=
        mul_le_mul_of_nonneg_right hsum h2
    _ = ∑ i, udisjMass (𝒜 i) (ℬ i) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i, (r i : ℝ) := Finset.sum_le_sum fun i _ =>
        nonnegRank_submatrix (𝒜 i) (ℬ i) (M i) ρ hρ (hM0 i) (h0 i) (h1 i) (r i) (hr i)

/-- **Observation 5.5.** If no row set of `𝒜` is disjoint from a column set of `ℬ`, then
`|𝒜| · |ℬ| ≤ 4^(n - 1)`. -/
theorem no_disjoint_pairs (𝒜 ℬ : Finset (Finset α))
    (h : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, ¬Disjoint a b) : 4 * (𝒜.card * ℬ.card) ≤ 4 ^ Fintype.card α := by
  have hdisj : Disjoint 𝒜 (ℬ.image compl) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
    exact h _ hx b hb disjoint_compl_left
  have hcard : 𝒜.card + ℬ.card ≤ 2 ^ Fintype.card α := by
    rw [← Finset.card_image_of_injective ℬ compl_injective, ← Finset.card_union_of_disjoint hdisj,
      ← Fintype.card_finset]
    exact Finset.card_le_univ _
  have h4 : (4 : ℕ) ^ Fintype.card α = (2 ^ Fintype.card α) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4]
  have h5 : 4 * (𝒜.card * ℬ.card) ≤ (𝒜.card + ℬ.card) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((𝒜.card : ℤ) - ℬ.card)]
  exact h5.trans (Nat.pow_le_pow_left hcard 2)

end Proof

end Lemmata.CommonInfoUDISJ
