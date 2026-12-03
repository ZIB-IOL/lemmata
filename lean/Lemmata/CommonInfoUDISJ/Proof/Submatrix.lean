module

public import Lemmata.CommonInfoUDISJ.Proof.Weighted
public import Lemmata.CommonInfoUDISJ.Proof.Extend
public import Lemmata.CommonInfoUDISJ.Proof.Rank
public import Mathlib.Data.Finset.Interval

@[expose] public section

/-!
# Submatrices of unique disjointness

For families `𝒜` of row sets and `ℬ` of column sets, a nonnegative matrix on `𝒜 × ℬ` with the
pattern of unique disjointness has common information at least `log 2 · ε · n / 8 + log p`
given the condition of unique disjointness, where `p` is the mass of the two families: the
probability, under the condition, that the row lies in `𝒜` and the column in `ℬ`. Hence the
nonnegative rank of a submatrix of shifted unique disjointness is at least `p · 2 ^ (n / (8 ρ))`.
The matrix is extended by zero to all 0/1 vectors, where it has the weighted pattern with the
indicator functions of the two families as weights.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of the sets of coins that allow a row set and a column set. -/
theorem sum_udisjCondition (a b : Finset α) :
    ∑ c, udisjCondition α c a b =
      if Disjoint a b then (2 : ℝ) ^ (Fintype.card α - a.card - b.card) else 0 := by
  have e : ∑ c, udisjCondition α c a b = ((Finset.Icc b aᶜ).card : ℝ) := by
    unfold udisjCondition
    rw [Finset.sum_boole]
    congr 2
    ext c
    rw [Finset.mem_filter, Finset.mem_Icc, le_compl_iff_disjoint_left]
    simp only [Finset.mem_univ, true_and]
    exact and_comm
  rw [e]
  split_ifs with hab
  · rw [Finset.card_Icc_finset (Finset.subset_compl_iff_disjoint_left.mpr hab),
      Finset.card_compl]
    push_cast
    rfl
  · rw [Finset.Icc_eq_empty, Finset.card_empty, Nat.cast_zero]
    exact fun hle => hab (Finset.subset_compl_iff_disjoint_left.mp hle)

theorem two_pow_sub_eq {n k : ℕ} (h : k ≤ n) :
    (2 : ℝ) ^ (n - k) = 4 ^ n * (1 / 2) ^ (n + k) := by
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h4, one_div, inv_pow, eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, ← pow_add]
  congr 1
  omega

section Transfer

variable (𝒜 ℬ : Finset (Finset α))

/-- The 0/1 vector of a row set of the family. -/
def rowVec (a : 𝒜) : α → Bool := vecSet.symm a.1

/-- The 0/1 vector of a column set of the family. -/
def colVec (b : ℬ) : α → Bool := vecSet.symm b.1

theorem rowVec_injective : Function.Injective (rowVec 𝒜) := fun _ _ h =>
  Subtype.ext (vecSet.symm.injective h)

theorem colVec_injective : Function.Injective (colVec ℬ) := fun _ _ h =>
  Subtype.ext (vecSet.symm.injective h)

theorem vecSet_rowVec (a : 𝒜) : vecSet (rowVec 𝒜 a) = a.1 := vecSet.apply_symm_apply _

theorem vecSet_colVec (b : ℬ) : vecSet (colVec ℬ b) = b.1 := vecSet.apply_symm_apply _

theorem exists_rowVec_iff (a : α → Bool) : (∃ a', rowVec 𝒜 a' = a) ↔ vecSet a ∈ 𝒜 := by
  constructor
  · rintro ⟨a', rfl⟩
    rw [vecSet_rowVec]
    exact a'.2
  · intro h
    exact ⟨⟨vecSet a, h⟩, vecSet.symm_apply_apply a⟩

theorem exists_colVec_iff (b : α → Bool) : (∃ b', colVec ℬ b' = b) ↔ vecSet b ∈ ℬ := by
  constructor
  · rintro ⟨b', rfl⟩
    rw [vecSet_colVec]
    exact b'.2
  · intro h
    exact ⟨⟨vecSet b, h⟩, vecSet.symm_apply_apply b⟩

/-- The condition on 0/1 vectors, restricted to the two families. -/
theorem boolCond_submatrix (c : α → Bool) (a : 𝒜) (b : ℬ) :
    boolCond α c (rowVec 𝒜 a) (colVec ℬ b) = udisjCondition α (vecSet c) a.1 b.1 := by
  rw [← udisjCondition_vecSet, vecSet_rowVec, vecSet_colVec]

/-- The total weight of the condition on the two families is `4^n` times their mass. -/
theorem sum_udisjCondition_eq_mass :
    ∑ c : Finset α, ∑ a : 𝒜, ∑ b : ℬ, udisjCondition α c a.1 b.1 =
      4 ^ Fintype.card α * udisjMass 𝒜 ℬ := by
  have e1 : ∑ c : Finset α, ∑ a : 𝒜, ∑ b : ℬ, udisjCondition α c a.1 b.1 =
      ∑ a : 𝒜, ∑ b : ℬ, ∑ c : Finset α, udisjCondition α c a.1 b.1 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have e2 : ∀ a b : Finset α, (if Disjoint a b then
      (2 : ℝ) ^ (Fintype.card α - a.card - b.card) else 0) =
        4 ^ Fintype.card α *
          (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0) := by
    intro a b
    split_ifs with hab
    · have hle : a.card + b.card ≤ Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hab]
        exact Finset.card_le_univ _
      rw [Nat.sub_sub, two_pow_sub_eq hle, add_assoc]
    · rw [mul_zero]
  rw [e1, udisjMass, Finset.mul_sum, ← Finset.sum_coe_sort 𝒜]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort ℬ]
  exact Finset.sum_congr rfl fun b _ => by rw [sum_udisjCondition, e2]

/-- The number of the triples of a set of coins, a row set of `𝒜` and a column set of `ℬ` that
the condition allows is `4^n` times the mass of the two families. -/
theorem sum_udisjCondition_mem :
    ∑ c : Finset α, ∑ a ∈ 𝒜, ∑ b ∈ ℬ, udisjCondition α c a b =
      4 ^ Fintype.card α * udisjMass 𝒜 ℬ := by
  rw [← sum_udisjCondition_eq_mass]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_coe_sort 𝒜]
  exact Finset.sum_congr rfl fun a _ => (Finset.sum_coe_sort ℬ _).symm

/-- **Common information of submatrices of unique disjointness.** Let `M` be a nonnegative
matrix on families `𝒜` of row sets and `ℬ` of column sets, with entries `1` on disjoint pairs
and `1 - ε` on pairs with exactly one common element, where `ε ≤ 1`. If the mass `p` of the two
families is positive, the common information of `M` given the condition of unique disjointness
is at least `log 2 · ε · n / 8 + log p`. -/
theorem commonInfo_submatrix (M : Matrix 𝒜 ℬ ℝ) (ε : ℝ) (hε1 : ε ≤ 1) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = 1)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) (hp : 0 < udisjMass 𝒜 ℬ) :
    log 2 * ε * Fintype.card α / 8 + log (udisjMass 𝒜 ℬ) ≤
      commonInfoGiven M fun c => (udisjCondition α c).submatrix Subtype.val Subtype.val := by
  refine le_commonInfoGiven hM0 fun k T U h => ?_
  -- the names of the coins
  have hre := seedInfo_reindex_index
    (ω := fun c : Finset α => ((udisjCondition α c).submatrix Subtype.val Subtype.val :
      Matrix 𝒜 ℬ ℝ)) (T := T) (U := U) (fun c a b => udisjCondition_nonneg c a.1 b.1) h.1 h.2.1
    vecSet (Equiv.refl _) (Equiv.refl _)
  have hcond : (fun (c : α → Bool) => ((boolCond α c).submatrix (rowVec 𝒜) (colVec ℬ) :
      Matrix 𝒜 ℬ ℝ)) = fun (z : α → Bool) (a : 𝒜) (b : ℬ) =>
        ((udisjCondition α (vecSet z)).submatrix Subtype.val Subtype.val : Matrix 𝒜 ℬ ℝ) a b := by
    funext z a b
    exact boolCond_submatrix 𝒜 ℬ z a b
  have hstep : seedInfo (fun (c : α → Bool) => ((boolCond α c).submatrix (rowVec 𝒜) (colVec ℬ) :
      Matrix 𝒜 ℬ ℝ)) T U =
        seedInfo (fun c : Finset α => ((udisjCondition α c).submatrix Subtype.val Subtype.val :
          Matrix 𝒜 ℬ ℝ)) T U := by
    rw [hcond]
    exact hre
  rw [← hstep, ← seedInfo_extend (boolCond α) boolCond_nonneg (rowVec_injective 𝒜)
    (colVec_injective ℬ) T U h.1 h.2.1]
  -- the extension by zero
  obtain ⟨Mx, hMx⟩ : ∃ Mx : Matrix (α → Bool) (α → Bool) ℝ,
      Mx = fun a b => ∑ k, extendRows (rowVec 𝒜) T a k * extendCols (colVec ℬ) U k b := ⟨_, rfl⟩
  have hfac : IsNonnegFactorization Mx (extendRows (rowVec 𝒜) T) (extendCols (colVec ℬ) U) :=
    ⟨extendRows_nonneg h.1, extendCols_nonneg h.2.1, fun a b => by rw [hMx]⟩
  have hin : ∀ (a : 𝒜) (b : ℬ), Mx (rowVec 𝒜 a) (colVec ℬ b) = M a b := by
    intro a b
    rw [hMx, h.2.2]
    exact Finset.sum_congr rfl fun k _ => by
      rw [extendRows_apply (rowVec_injective 𝒜), extendCols_apply (colVec_injective ℬ)]
  have hrow0 : ∀ a b, vecSet a ∉ 𝒜 → Mx a b = 0 := by
    intro a b ha
    rw [hMx]
    exact Finset.sum_eq_zero fun k _ => by
      rw [extendRows_of_notMem T (fun h => ha ((exists_rowVec_iff 𝒜 a).mp h)), zero_mul]
  have hcol0 : ∀ a b, vecSet b ∉ ℬ → Mx a b = 0 := by
    intro a b hb
    rw [hMx]
    exact Finset.sum_eq_zero fun k _ => by
      rw [extendCols_of_notMem U k (fun h => hb ((exists_colVec_iff ℬ b).mp h)), mul_zero]
  obtain ⟨φ, hφdef⟩ : ∃ φ : (α → Bool) → ℝ, φ = fun a => if vecSet a ∈ 𝒜 then 1 else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : (α → Bool) → ℝ, ψ = fun b => if vecSet b ∈ ℬ then 1 else 0 :=
    ⟨_, rfl⟩
  have hφ : ∀ a, 0 ≤ φ a := fun a => by
    rw [hφdef]
    simp only
    split_ifs <;> norm_num
  have hψ : ∀ b, 0 ≤ ψ b := fun b => by
    rw [hψdef]
    simp only
    split_ifs <;> norm_num
  -- the entries in terms of the weights
  have hentry : ∀ a b (v : ℝ), (∀ (ha : vecSet a ∈ 𝒜) (hb : vecSet b ∈ ℬ),
      M ⟨vecSet a, ha⟩ ⟨vecSet b, hb⟩ = v) → Mx a b = v * (φ a * ψ b) := by
    intro a b v hv
    rw [hφdef, hψdef]
    simp only
    by_cases ha : vecSet a ∈ 𝒜
    · by_cases hb : vecSet b ∈ ℬ
      · have e := hin ⟨vecSet a, ha⟩ ⟨vecSet b, hb⟩
        have ea : rowVec 𝒜 ⟨vecSet a, ha⟩ = a := vecSet.symm_apply_apply a
        have eb : colVec ℬ ⟨vecSet b, hb⟩ = b := vecSet.symm_apply_apply b
        rw [ea, eb] at e
        rw [e, hv ha hb, ite_eq_left ha, ite_eq_left hb]
        ring
      · rw [hcol0 a b hb, ite_eq_right hb]
        ring
    · rw [hrow0 a b ha, ite_eq_right ha]
      ring
  have hpat : IsWeightedPattern ε φ ψ Mx := by
    refine ⟨fun a b hab => ?_, fun a b j haj hbj hab => ?_⟩
    · rw [hentry a b 1 fun ha hb => h0 _ _ (by
        rw [Finset.disjoint_left]
        intro i hia hib
        exact hab i ⟨(mem_vecSet a i).mp hia, (mem_vecSet b i).mp hib⟩), one_mul]
    · refine hentry a b (1 - ε) fun ha hb => h1 _ _ ?_
      have e : vecSet a ∩ vecSet b = {j} := by
        ext i
        simp only [Finset.mem_inter, mem_vecSet, Finset.mem_singleton]
        constructor
        · rintro ⟨hia, hib⟩
          by_contra hij
          exact hab i hij ⟨hia, hib⟩
        · rintro rfl
          exact ⟨haj, hbj⟩
      rw [e, Finset.card_singleton]
  -- the weights of the triples are zero or one
  have h01 : ∀ c a b, boolCond α c a b * Mx a b = 0 ∨ boolCond α c a b * Mx a b = 1 := by
    intro c a b
    by_cases hc : boolCond α c a b = 0
    · left
      rw [hc, zero_mul]
    · have hd := disjoint_of_weight_ne_zero hc
      have hc1 : boolCond α c a b = 1 := by
        have hc' := hc
        rw [boolCond, rowW_eq_ite, colW_eq_ite] at hc' ⊢
        split_ifs at hc' ⊢ <;> simp_all
      rw [hc1, one_mul, hpat.1 a b hd, hφdef, hψdef]
      simp only
      split_ifs <;> simp
  -- the total weight
  have hWeq : ∑ y, seedWeight (boolCond α) (extendRows (rowVec 𝒜) T) (extendCols (colVec ℬ) U) y =
      4 ^ Fintype.card α * udisjMass 𝒜 ℬ := by
    rw [sum_seedWeight_extend (boolCond α) (rowVec_injective 𝒜) (colVec_injective ℬ) T U,
      sum_seedWeight_of_factorization _ h, ← sum_udisjCondition_eq_mass,
      ← Equiv.sum_comp vecSet]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.submatrix_apply, boolCond_submatrix]
    by_cases hc : udisjCondition α (vecSet c) a.1 b.1 = 0
    · rw [hc, zero_mul]
    · have hd : Disjoint a.1 b.1 := by
        unfold udisjCondition at hc
        split_ifs at hc with hcond
        · exact Finset.disjoint_of_subset_right hcond.2 hcond.1
        · exact absurd rfl hc
      rw [h0 a b hd, mul_one]
  have hW : 0 < ∑ y, seedWeight (boolCond α) (extendRows (rowVec 𝒜) T)
      (extendCols (colVec ℬ) U) y := by
    rw [hWeq]
    positivity
  have hA := seedInfo_weighted_ge hε1 hφ hψ hpat hfac hW
  have hB := condEntropy_seed_ge hfac hW h01
  rw [hWeq, log_mul (by positivity) hp.ne', log_pow] at hB
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [h4] at hB
  nlinarith

theorem udisjMass_nonneg : 0 ≤ udisjMass 𝒜 ℬ :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · positivity
    · exact le_rfl

/-- If the mass of two families is positive, they contain a disjoint pair. -/
theorem exists_disjoint_of_udisjMass_pos (hp : 0 < udisjMass 𝒜 ℬ) :
    ∃ a ∈ 𝒜, ∃ b ∈ ℬ, Disjoint a b := by
  by_contra hno
  push Not at hno
  have h0 : udisjMass 𝒜 ℬ = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ite_eq_right (hno a ha b hb)
  linarith

namespace Proof

/-- **Nonnegative rank of submatrices of shifted unique disjointness.** Let `M` be a
nonnegative matrix on families `𝒜` of row sets and `ℬ` of column sets with entries `ρ ≥ 1` on
disjoint pairs and `ρ - 1` on pairs with exactly one common element. Then the nonnegative rank
of `M` is at least `p · 2 ^ (n / (8 ρ))`, where `p` is the mass of the two families. -/
theorem nonnegRank_submatrix (M : Matrix 𝒜 ℬ ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a.1 b.1 → M a b = ρ)
    (h1 : ∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1) (r : ℕ) (hr : nonnegRank M ≤ r) :
    udisjMass 𝒜 ℬ * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r := by
  have hρ0 : 0 < ρ := by linarith
  rcases (udisjMass_nonneg 𝒜 ℬ).eq_or_lt with hp | hp
  · rw [← hp, zero_mul]
    exact Nat.cast_nonneg r
  obtain ⟨a, ha, b, hb, hab⟩ := exists_disjoint_of_udisjMass_pos 𝒜 ℬ hp
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    have hz : nonnegRank M = 0 := le_antisymm (by simpa using hr) zero_le
    have hM : M = 0 := (nonnegRank_small M).1.mp hz
    have h00 := h0 ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [hM] at h00
    simp only [Matrix.zero_apply] at h00
    linarith
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix 𝒜 ℬ ℝ, M' = fun a b => ρ⁻¹ * M a b * 1 := ⟨_, rfl⟩
  have hr' : nonnegRank M' ≤ r := by
    rw [hM']
    exact (nonnegRank_scale M (fun _ => ρ⁻¹) (fun _ => 1) (fun _ => (inv_pos.mpr hρ0).le)
      fun _ => zero_le_one).trans hr
  have hci := commonInfo_submatrix 𝒜 ℬ M' (1 / ρ) (by rw [div_le_one hρ0]; exact hρ)
    (fun a b => by
      rw [hM']
      exact mul_nonneg (mul_nonneg (inv_pos.mpr hρ0).le (hM0 a b)) zero_le_one)
    (fun a b h => by
      rw [hM']
      simp only
      rw [h0 a b h]
      field_simp)
    (fun a b h => by
      rw [hM']
      simp only
      rw [h1 a b h]
      field_simp) hp
  have hlog := commonInfo_le_log_rank M'
    (fun c => (udisjCondition α c).submatrix Subtype.val Subtype.val)
    (fun c a b => udisjCondition_nonneg c a.1 b.1) r hr'
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have h2 : (0 : ℝ) < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) := rpow_pos_of_pos two_pos _
  rw [← log_le_log_iff (mul_pos hp h2) hrpos, log_mul hp.ne' h2.ne', log_rpow two_pos]
  have e : (Fintype.card α : ℝ) / (8 * ρ) * log 2 = log 2 * (1 / ρ) * Fintype.card α / 8 := by
    field_simp
  rw [e]
  linarith

end Proof

end Transfer

end Lemmata.CommonInfoUDISJ
