module

public import Lemmata.CommonInfoUDISJ.Proof.Removal

@[expose] public section

/-!
# The average over all submatrices with given numbers of rows and columns

Corollary 5.3 of the paper for the uniform distribution: the nonnegative ranks of all
submatrices with `R` rows and `C` columns of a matrix with the shifted pattern of unique
disjointness are on average at least `(R / 2^n) (C / 2^n) · 2 ^ (n / (8 ρ))`. A row set lies in
`C(2^n - 1, R - 1)` of the families of `R` row sets, so the masses of all pairs of families add
up to `C(2^n - 1, R - 1) · C(2^n - 1, C - 1)`.
-/

namespace Lemmata.CommonInfoUDISJ

open Lemmata.ExtendedFormulations Real

/-- Summing over all subsets with `k` elements of a finite type, and then over the elements of
the subset, counts every element `C(N - 1, k - 1)` times. -/
theorem sum_powersetCard_sum {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ) (hk : 1 ≤ k)
    (f : β → ℝ) :
    ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset β), ∑ x ∈ s, f x =
      ((Fintype.card β - 1).choose (k - 1) : ℝ) * ∑ x, f x := by
  rw [Finset.sum_congr rfl fun s _ => sum_mem_eq_sum_ite s f, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := Finset.card_filter_powersetCard_subset ({x} : Finset β) Finset.univ k
    (Finset.subset_univ _) (by rw [Finset.card_singleton]; exact hk)
  rw [Finset.card_singleton, Finset.card_univ] at hcount
  have hfilter : (Finset.powersetCard k (Finset.univ : Finset β)).filter (fun s => x ∈ s) =
      (Finset.powersetCard k Finset.univ).filter (fun s => {x} ⊆ s) :=
    Finset.filter_congr fun s _ => Finset.singleton_subset_iff.symm
  rw [hfilter, hcount]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The masses of all pairs of a family of `R` row sets and a family of `C` column sets add up
to `C(2^n - 1, R - 1) · C(2^n - 1, C - 1)`. -/
theorem sum_udisjMass_powersetCard (R C : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C) :
    ∑ 𝒜 ∈ Finset.powersetCard R (Finset.univ : Finset (Finset α)),
      ∑ ℬ ∈ Finset.powersetCard C (Finset.univ : Finset (Finset α)), udisjMass 𝒜 ℬ =
        ((2 ^ Fintype.card α - 1).choose (R - 1) : ℝ) *
          ((2 ^ Fintype.card α - 1).choose (C - 1) : ℝ) := by
  obtain ⟨w, hw⟩ : ∃ w : Finset α → Finset α → ℝ, w = fun a b =>
      if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0 := ⟨_, rfl⟩
  have hmass : ∀ 𝒜 ℬ : Finset (Finset α), udisjMass 𝒜 ℬ = ∑ a ∈ 𝒜, ∑ b ∈ ℬ, w a b := by
    intro 𝒜 ℬ
    rw [hw, udisjMass]
  have hwtot : ∑ a, ∑ b, w a b = 1 := by
    have h := udisjMass_univ (α := α)
    rw [hmass] at h
    exact h
  have hcard : Fintype.card (Finset α) = 2 ^ Fintype.card α := Fintype.card_finset
  -- the inner sum, for a fixed family of row sets
  have hinner : ∀ 𝒜 : Finset (Finset α),
      ∑ ℬ ∈ Finset.powersetCard C (Finset.univ : Finset (Finset α)), udisjMass 𝒜 ℬ =
        ∑ a ∈ 𝒜, ((2 ^ Fintype.card α - 1).choose (C - 1) : ℝ) * ∑ b, w a b := by
    intro 𝒜
    rw [Finset.sum_congr rfl fun ℬ _ => hmass 𝒜 ℬ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_powersetCard_sum C hC (fun b => w a b), hcard]
  rw [Finset.sum_congr rfl fun 𝒜 _ => hinner 𝒜]
  have h2 := sum_powersetCard_sum R hR
    (fun a => ((2 ^ Fintype.card α - 1).choose (C - 1) : ℝ) * ∑ b, w a b)
  beta_reduce at h2
  rw [hcard, ← Finset.mul_sum, hwtot, mul_one] at h2
  exact h2

/-- `k · C(N, k) = N · C(N - 1, k - 1)` for `N ≥ 1` and `k ≥ 1`. -/
theorem mul_choose_eq_mul_choose_pred {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    k * N.choose k = N * (N - 1).choose (k - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]

namespace Proof

/-- **Corollary 5.3**, for the uniform distribution on the submatrices with `R` rows and `C`
columns. -/
theorem random_submatrices_uniform (M : Matrix (Finset α) (Finset α) ℝ) (ρ : ℝ) (R C : ℕ)
    (r : Finset (Finset α) → Finset (Finset α) → ℕ) (hρ : 1 ≤ ρ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a b → M a b = ρ) (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = ρ - 1)
    (hr : ∀ 𝒜 ℬ : Finset (Finset α), 𝒜.card = R → ℬ.card = C →
      nonnegRank (M.submatrix (Subtype.val : 𝒜 → Finset α) (Subtype.val : ℬ → Finset α)) ≤
        r 𝒜 ℬ) :
    (R : ℝ) * C / 4 ^ Fintype.card α * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) *
        (((2 ^ Fintype.card α).choose R : ℝ) * ((2 ^ Fintype.card α).choose C : ℝ)) ≤
      ∑ 𝒜 ∈ Finset.powersetCard R (Finset.univ : Finset (Finset α)),
        ∑ ℬ ∈ Finset.powersetCard C (Finset.univ : Finset (Finset α)), (r 𝒜 ℬ : ℝ) := by
  have hsum0 : (0 : ℝ) ≤ ∑ 𝒜 ∈ Finset.powersetCard R (Finset.univ : Finset (Finset α)),
      ∑ ℬ ∈ Finset.powersetCard C (Finset.univ : Finset (Finset α)), (r 𝒜 ℬ : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos R with hR | hR
  · refine le_trans (le_of_eq ?_) hsum0
    rw [hR]
    simp
  rcases Nat.eq_zero_or_pos C with hC | hC
  · refine le_trans (le_of_eq ?_) hsum0
    rw [hC]
    simp
  have hN : 1 ≤ 2 ^ Fintype.card α := Nat.one_le_two_pow
  have eR := mul_choose_eq_mul_choose_pred hN hR
  have eC := mul_choose_eq_mul_choose_pred hN hC
  have eR' : (R : ℝ) * ((2 ^ Fintype.card α).choose R : ℝ) =
      2 ^ Fintype.card α * ((2 ^ Fintype.card α - 1).choose (R - 1) : ℝ) := by exact_mod_cast eR
  have eC' : (C : ℝ) * ((2 ^ Fintype.card α).choose C : ℝ) =
      2 ^ Fintype.card α * ((2 ^ Fintype.card α - 1).choose (C - 1) : ℝ) := by exact_mod_cast eC
  have h4 : (4 : ℝ) ^ Fintype.card α = 2 ^ Fintype.card α * 2 ^ Fintype.card α := by
    rw [← mul_pow]
    norm_num
  have h2pos : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  have hlhs : (R : ℝ) * C / 4 ^ Fintype.card α * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) *
      (((2 ^ Fintype.card α).choose R : ℝ) * ((2 ^ Fintype.card α).choose C : ℝ)) =
        ((2 ^ Fintype.card α - 1).choose (R - 1) : ℝ) *
          ((2 ^ Fintype.card α - 1).choose (C - 1) : ℝ) *
            2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) := by
    have key : ∀ x y N P cR cC dR dC : ℝ, 0 < N → x * cR = N * dR → y * cC = N * dC →
        x * y / (N * N) * P * (cR * cC) = dR * dC * P := by
      intro x y N P cR cC dR dC hN0 e1 e2
      have e3 : x * y / (N * N) * P * (cR * cC) = (x * cR) * (y * cC) / (N * N) * P := by ring
      rw [e3, e1, e2]
      field_simp
    rw [h4]
    exact key _ _ _ _ _ _ _ _ h2pos eR' eC'
  rw [hlhs, ← sum_udisjMass_powersetCard R C hR hC, Finset.sum_mul]
  refine Finset.sum_le_sum fun 𝒜 h𝒜 => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ℬ hℬ => ?_
  exact nonnegRank_submatrix 𝒜 ℬ _ ρ hρ (fun a b => hM0 a.1 b.1) (fun a b h => h0 a.1 b.1 h)
    (fun a b h => h1 a.1 b.1 h) (r 𝒜 ℬ)
    (hr 𝒜 ℬ (Finset.mem_powersetCard.mp h𝒜).2 (Finset.mem_powersetCard.mp hℬ).2)

end Proof

end Lemmata.CommonInfoUDISJ
