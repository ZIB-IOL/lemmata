module

public import Lemmata.CommonInfoUDISJ.Proof.SeedMass

@[expose] public section

/-!
# Gluing seeds

Let a nonnegative matrix be the sum of three nonnegative matrices with disjoint supports, each
with a nonnegative factorization. The three factorizations together are a factorization of the
sum, and the information of its seed, without normalization, is at most the sum of the three
informations plus the total weight times `log 3`. The same holds for a family of matrices that
sum to a matrix, with the difference of the entry masses and the logarithm of the size of the
family in place of `log 3`.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {Λ I J : Type*} [Fintype Λ] [Fintype I] [Fintype J]

/-- **Three parts with disjoint supports.** -/
theorem glue_three {K₀ K₁ K₂ : Type*} [Fintype K₀] [Fintype K₁] [Fintype K₂]
    {ω : Λ → Matrix I J ℝ} (hω : ∀ z a b, 0 ≤ ω z a b) (T₀ : Matrix I K₀ ℝ) (U₀ : Matrix K₀ J ℝ)
    (T₁ : Matrix I K₁ ℝ) (U₁ : Matrix K₁ J ℝ) (T₂ : Matrix I K₂ ℝ) (U₂ : Matrix K₂ J ℝ)
    (hT₀ : ∀ a k, 0 ≤ T₀ a k) (hU₀ : ∀ k b, 0 ≤ U₀ k b) (hT₁ : ∀ a k, 0 ≤ T₁ a k)
    (hU₁ : ∀ k b, 0 ≤ U₁ k b) (hT₂ : ∀ a k, 0 ≤ T₂ a k) (hU₂ : ∀ k b, 0 ≤ U₂ k b)
    (hdisj : ∀ a b, (∑ k, T₁ a k * U₁ k b = 0 ∧ ∑ k, T₂ a k * U₂ k b = 0) ∨
      (∑ k, T₀ a k * U₀ k b = 0 ∧ ∑ k, T₂ a k * U₂ k b = 0) ∨
      (∑ k, T₀ a k * U₀ k b = 0 ∧ ∑ k, T₁ a k * U₁ k b = 0))
    (M : Matrix I J ℝ)
    (hM : ∀ a b, M a b = ∑ k, T₀ a k * U₀ k b + (∑ k, T₁ a k * U₁ k b + ∑ k, T₂ a k * U₂ k b)) :
    (∑ z, ∑ a, ∑ b, ω z a b * M a b) * commonInfoGiven M ω ≤
      seedMass ω T₀ U₀ + seedMass ω T₁ U₁ + seedMass ω T₂ U₂ +
        (∑ z, ∑ a, ∑ b, ω z a b * M a b) * log 3 := by
  obtain ⟨T, hTdef⟩ : ∃ T : Matrix I (K₀ ⊕ (K₁ ⊕ K₂)) ℝ,
      T = fun a => Sum.elim (T₀ a) (Sum.elim (T₁ a) (T₂ a)) := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (K₀ ⊕ (K₁ ⊕ K₂)) J ℝ,
      U = fun k b => Sum.elim (fun k => U₀ k b)
        (Sum.elim (fun k => U₁ k b) (fun k => U₂ k b)) k := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : K₀ ⊕ (K₁ ⊕ K₂) → Fin 3,
      ℓ = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2)) := ⟨_, rfl⟩
  have hT : ∀ a k, 0 ≤ T a k := by
    intro a k
    rw [hTdef]
    rcases k with k | k | k
    · exact hT₀ a k
    · exact hT₁ a k
    · exact hT₂ a k
  have hU : ∀ k b, 0 ≤ U k b := by
    intro k b
    rw [hUdef]
    rcases k with k | k | k
    · exact hU₀ k b
    · exact hU₁ k b
    · exact hU₂ k b
  have hprod : ∀ a b, ∑ k, T a k * U k b = M a b := by
    intro a b
    rw [hM, hTdef, hUdef, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hfac : IsNonnegFactorization M T U := ⟨hT, hU, fun a b => (hprod a b).symm⟩
  -- the three parts
  have hp0 : ∀ a b, ∑ k, T a k * maskU ℓ 0 U k b = ∑ k, T₀ a k * U₀ k b := by
    intro a b
    rw [hTdef, hUdef, hℓ, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [maskU]
  have hp1 : ∀ a b, ∑ k, T a k * maskU ℓ 1 U k b = ∑ k, T₁ a k * U₁ k b := by
    intro a b
    rw [hTdef, hUdef, hℓ, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [maskU]
  have hp2 : ∀ a b, ∑ k, T a k * maskU ℓ 2 U k b = ∑ k, T₂ a k * U₂ k b := by
    intro a b
    rw [hTdef, hUdef, hℓ, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [maskU]
  have hs0 : seedMass ω T (maskU ℓ 0 U) = seedMass ω T₀ U₀ := by
    rw [seedMass_comp_injective ω T (maskU ℓ 0 U) (e := Sum.inl) Sum.inl_injective (by
      rintro (k | k | k) hk b
      · exact absurd ⟨k, rfl⟩ hk
      · rw [hℓ]
        simp [maskU]
      · rw [hℓ]
        simp [maskU])]
    rw [hTdef, hUdef, hℓ]
    simp [maskU]
  have hs1 : seedMass ω T (maskU ℓ 1 U) = seedMass ω T₁ U₁ := by
    rw [seedMass_comp_injective ω T (maskU ℓ 1 U) (e := fun k => Sum.inr (Sum.inl k))
      (fun k₁ k₂ h => Sum.inl_injective (Sum.inr_injective h)) (by
      rintro (k | k | k) hk b
      · rw [hℓ]
        simp [maskU]
      · exact absurd ⟨k, rfl⟩ hk
      · rw [hℓ]
        simp [maskU])]
    rw [hTdef, hUdef, hℓ]
    simp [maskU]
  have hs2 : seedMass ω T (maskU ℓ 2 U) = seedMass ω T₂ U₂ := by
    rw [seedMass_comp_injective ω T (maskU ℓ 2 U) (e := fun k => Sum.inr (Sum.inr k))
      (fun k₁ k₂ h => Sum.inr_injective (Sum.inr_injective h)) (by
      rintro (k | k | k) hk b
      · rw [hℓ]
        simp [maskU]
      · rw [hℓ]
        simp [maskU]
      · exact absurd ⟨k, rfl⟩ hk)]
    rw [hTdef, hUdef, hℓ]
    simp [maskU]
  -- the entry masses
  have hentry : entryMass ω (fun a b => ∑ k, T a k * U k b) -
      ∑ i, entryMass ω (fun a b => ∑ k, T a k * maskU ℓ i U k b) = 0 := by
    rw [Fin.sum_univ_three, sub_eq_zero]
    simp only [entryMass, hp0, hp1, hp2, hprod]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hM a b]
    rcases hdisj a b with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
    · rw [h1, h2]
      simp
    · rw [h0, h2]
      simp
    · rw [h0, h1]
      simp
  have hglue := seedMass_le_sum_mask hω hT hU ℓ
  rw [hentry, Fin.sum_univ_three, hs0, hs1, hs2, add_zero, Fintype.card_fin] at hglue
  have hW : ∑ y, seedWeight ω T U y = ∑ z, ∑ a, ∑ b, ω z a b * M a b :=
    sum_seedWeight_of_factorization ω hfac
  have hmul := mul_seedInfo hω hT hU
  rw [hW] at hmul
  have hinfo := commonInfoGiven_le hω hfac
  have hW0 : 0 ≤ ∑ z, ∑ a, ∑ b, ω z a b * M a b :=
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hω z a b) (by
        rw [← hprod]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hT a k) (hU k b))
  have h1 := mul_le_mul_of_nonneg_left hinfo hW0
  simp only [hprod] at hglue
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [e3] at hglue
  linarith

/-- **A family of parts.** Let a nonnegative matrix be the sum of the matrices of a finite
family of nonnegative factorizations. Then the total weight times its common information is at
most the sum of the informations without normalization of the parts, plus the difference of the
entry masses, plus the total weight times the logarithm of the size of the family. -/
theorem glue_family {ι : Type*} [Fintype ι] [DecidableEq ι] {ω : Λ → Matrix I J ℝ}
    (hω : ∀ z a b, 0 ≤ ω z a b) (k : ι → ℕ) (T : ∀ i, Matrix I (Fin (k i)) ℝ)
    (U : ∀ i, Matrix (Fin (k i)) J ℝ) (hT : ∀ i a κ, 0 ≤ T i a κ) (hU : ∀ i κ b, 0 ≤ U i κ b)
    (M : Matrix I J ℝ) (hM : ∀ a b, M a b = ∑ i, ∑ κ, T i a κ * U i κ b) :
    (∑ z, ∑ a, ∑ b, ω z a b * M a b) * commonInfoGiven M ω ≤
      ∑ i, seedMass ω (T i) (U i) +
        (entryMass ω M - ∑ i, entryMass ω fun a b => ∑ κ, T i a κ * U i κ b) +
        (∑ z, ∑ a, ∑ b, ω z a b * M a b) * log (Fintype.card ι) := by
  obtain ⟨Tg, hTg⟩ : ∃ Tg : Matrix I (Σ i, Fin (k i)) ℝ, Tg = fun a x => T x.1 a x.2 :=
    ⟨_, rfl⟩
  obtain ⟨Ug, hUg⟩ : ∃ Ug : Matrix (Σ i, Fin (k i)) J ℝ, Ug = fun x b => U x.1 x.2 b :=
    ⟨_, rfl⟩
  have hTg0 : ∀ a x, 0 ≤ Tg a x := fun a x => by
    rw [hTg]
    exact hT x.1 a x.2
  have hUg0 : ∀ x b, 0 ≤ Ug x b := fun x b => by
    rw [hUg]
    exact hU x.1 x.2 b
  have hprod : ∀ a b, ∑ x, Tg a x * Ug x b = M a b := by
    intro a b
    rw [hM, hTg, hUg, Fintype.sum_sigma]
  have hfac : IsNonnegFactorization M Tg Ug := ⟨hTg0, hUg0, fun a b => (hprod a b).symm⟩
  have hpart : ∀ i a b, ∑ x, Tg a x * maskU Sigma.fst i Ug x b = ∑ κ, T i a κ * U i κ b := by
    intro i a b
    rw [hTg, hUg, Fintype.sum_sigma, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun κ _ => by simp only [maskU, ↓reduceIte]
    · intro j _ hj
      exact Finset.sum_eq_zero fun κ _ => by simp only [maskU, hj, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hs : ∀ i, seedMass ω Tg (maskU Sigma.fst i Ug) = seedMass ω (T i) (U i) := by
    intro i
    rw [seedMass_comp_injective ω Tg (maskU Sigma.fst i Ug) (e := Sigma.mk i)
      sigma_mk_injective (by
        rintro ⟨j, κ⟩ hx b
        have hj : j ≠ i := by
          rintro rfl
          exact hx ⟨κ, rfl⟩
        simp only [maskU, hj, ↓reduceIte])]
    rw [hTg, hUg]
    simp only [maskU, ↓reduceIte]
  have hglue := seedMass_le_sum_mask hω hTg0 hUg0 (Sigma.fst : (Σ i, Fin (k i)) → ι)
  simp only [hs, hpart, hprod] at hglue
  have hentry : entryMass ω (fun a b => M a b) = entryMass ω M := rfl
  rw [hentry] at hglue
  have hW : ∑ y, seedWeight ω Tg Ug y = ∑ z, ∑ a, ∑ b, ω z a b * M a b :=
    sum_seedWeight_of_factorization ω hfac
  have hmul := mul_seedInfo hω hTg0 hUg0
  rw [hW] at hmul
  have hinfo := commonInfoGiven_le hω hfac
  have hW0 : 0 ≤ ∑ z, ∑ a, ∑ b, ω z a b * M a b :=
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hω z a b) (by
        rw [← hprod]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hTg0 a x) (hUg0 x b))
  have h1 := mul_le_mul_of_nonneg_left hinfo hW0
  linarith

end Lemmata.CommonInfoUDISJ
