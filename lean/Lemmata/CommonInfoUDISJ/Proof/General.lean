module

public import Lemmata.CommonInfoUDISJ.Proof.Glue
public import Lemmata.CommonInfoUDISJ.Proof.Extend

@[expose] public section

/-!
# Submatrices of arbitrary nonnegative matrices

Two general statements of Section 5 of the paper. If rows and columns of a nonnegative matrix
are removed, the common information of the remaining submatrix, weighted with its probability,
is at least the common information of the matrix minus `log 3` and minus the logarithms of the
numbers of removed rows and columns, weighted with the probabilities that the row, or the
column, is removed (Theorem 5.6, in a corrected form). For a family of submatrices that covers
every entry the same number of times, the average common information of a member is at least
the common information of the matrix plus the logarithm of the fraction of the members that
contain an entry (Theorem 5.2). In both proofs seeds of the submatrices are glued to a seed of
the matrix.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {Λ I J : Type*} [Fintype Λ] [Fintype I] [Fintype J]

/-- Every nonnegative matrix has a seed whose information is close to the common information. -/
theorem exists_seed_lt {M : Matrix I J ℝ} (hM : ∀ a b, 0 ≤ M a b) (ω : Λ → Matrix I J ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
      IsNonnegFactorization M T U ∧ seedInfo ω T U < commonInfoGiven M ω + ε := by
  have hne : {v | ∃ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
      IsNonnegFactorization M T U ∧ seedInfo ω T U = v}.Nonempty := by
    obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp (Proof.nonnegRank_le_card_rows M hM)
    exact ⟨_, _, T, U, hf, rfl⟩
  have hlt : sInf {v | ∃ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
      IsNonnegFactorization M T U ∧ seedInfo ω T U = v} < commonInfoGiven M ω + ε :=
    lt_add_of_pos_right (commonInfoGiven M ω) hε
  obtain ⟨v, ⟨k, T, U, hf, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨k, T, U, hf, hv⟩

variable [DecidableEq I] [DecidableEq J]

section Parts

variable (M : Matrix I J ℝ) (R : Finset I) (C : Finset J)

omit [Fintype J] [DecidableEq J] in
/-- The rows outside `R`, factorized through the rows. -/
theorem sum_rowPart (a : I) (b : J) :
    ∑ a' : {a : I // a ∉ R}, (if a = a'.1 then (1 : ℝ) else 0) * M a'.1 b =
      if a ∈ R then 0 else M a b := by
  by_cases ha : a ∈ R
  · rw [ite_eq_left ha]
    refine Finset.sum_eq_zero fun a' _ => ?_
    have hne : a ≠ a'.1 := fun h => a'.2 (h ▸ ha)
    rw [ite_eq_right hne, zero_mul]
  · rw [ite_eq_right ha, Finset.sum_eq_single ⟨a, ha⟩]
    · rw [ite_eq_left rfl, one_mul]
    · intro a' _ hne
      have hne' : a ≠ a'.1 := fun h => hne (Subtype.ext h.symm)
      rw [ite_eq_right hne', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

omit [Fintype I] in
/-- The entries with the row in `R` and the column outside `C`, factorized through the
columns. -/
theorem sum_colPart (a : I) (b : J) :
    ∑ b' : {b : J // b ∉ C}, (if a ∈ R then M a b'.1 else 0) *
        (if b = b'.1 then (1 : ℝ) else 0) =
      if a ∈ R then (if b ∈ C then 0 else M a b) else 0 := by
  by_cases ha : a ∈ R
  · rw [ite_eq_left ha]
    by_cases hb : b ∈ C
    · rw [ite_eq_left hb]
      refine Finset.sum_eq_zero fun b' _ => ?_
      have hne : b ≠ b'.1 := fun h => b'.2 (h ▸ hb)
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hb, Finset.sum_eq_single ⟨b, hb⟩]
      · rw [ite_eq_left ha, ite_eq_left rfl, mul_one]
      · intro b' _ hne
        have hne' : b ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
        rw [ite_eq_right hne', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right ha]
    exact Finset.sum_eq_zero fun b' _ => by rw [ite_eq_right ha, zero_mul]

omit [Fintype I] [Fintype J] in
/-- The entries with the row in `R` and the column in `C`, through a factorization of the
submatrix. -/
theorem sum_inPart {k : ℕ} {T' : Matrix R (Fin k) ℝ} {U' : Matrix (Fin k) C ℝ}
    (h' : IsNonnegFactorization (M.submatrix (Subtype.val : R → I) (Subtype.val : C → J)) T' U')
    (a : I) (b : J) :
    ∑ κ, extendRows (Subtype.val : R → I) T' a κ * extendCols (Subtype.val : C → J) U' κ b =
      if a ∈ R then (if b ∈ C then M a b else 0) else 0 := by
  by_cases ha : a ∈ R
  · rw [ite_eq_left ha]
    by_cases hb : b ∈ C
    · rw [ite_eq_left hb]
      have e := h'.2.2 ⟨a, ha⟩ ⟨b, hb⟩
      rw [Matrix.submatrix_apply] at e
      rw [e]
      refine Finset.sum_congr rfl fun κ _ => ?_
      have e1 := extendRows_apply (f := (Subtype.val : R → I)) Subtype.val_injective T' ⟨a, ha⟩ κ
      have e2 := extendCols_apply (g := (Subtype.val : C → J)) Subtype.val_injective U' κ ⟨b, hb⟩
      rw [e1, e2]
    · rw [ite_eq_right hb]
      refine Finset.sum_eq_zero fun κ _ => ?_
      rw [extendCols_of_notMem U' κ (fun ⟨b', hb'⟩ => hb (hb' ▸ b'.2)), mul_zero]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun κ _ => ?_
    rw [extendRows_of_notMem T' (fun ⟨a', ha'⟩ => ha (ha' ▸ a'.2)), zero_mul]

end Parts

/-- The number of the elements outside a finite set. -/
theorem card_subtype_notMem {β : Type*} [Fintype β] [DecidableEq β] (s : Finset β) :
    Fintype.card {b : β // b ∉ s} = sᶜ.card := by
  rw [Fintype.card_subtype]
  congr 1
  ext b
  simp

namespace Proof

/-- **Removal of rows and columns, for one seed of the submatrix.** -/
theorem removal_seed (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (R : Finset I) (C : Finset J)
    (hM0 : ∀ a b, 0 ≤ M a b) (hω : ∀ z a b, 0 ≤ ω z a b) {k : ℕ} (T' : Matrix R (Fin k) ℝ)
    (U' : Matrix (Fin k) C ℝ)
    (h' : IsNonnegFactorization (M.submatrix (Subtype.val : R → I) (Subtype.val : C → J))
      T' U') :
    (∑ z, ∑ a, ∑ b, ω z a b * M a b) * commonInfoGiven M ω ≤
      (∑ z, ∑ a ∈ R, ∑ b ∈ C, ω z a b * M a b) *
          seedInfo (fun z => (ω z).submatrix (Subtype.val : R → I) (Subtype.val : C → J)) T' U' +
        (∑ z, ∑ a ∈ Rᶜ, ∑ b, ω z a b * M a b) * log Rᶜ.card +
        (∑ z, ∑ a ∈ R, ∑ b ∈ Cᶜ, ω z a b * M a b) * log Cᶜ.card +
        (∑ z, ∑ a, ∑ b, ω z a b * M a b) * log 3 := by
  -- the three parts
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : Matrix I {a : I // a ∉ R} ℝ,
      T₁ = fun a a' => if a = a'.1 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁def⟩ : ∃ U₁ : Matrix {a : I // a ∉ R} J ℝ, U₁ = fun a' b => M a'.1 b :=
    ⟨_, rfl⟩
  obtain ⟨T₂, hT₂def⟩ : ∃ T₂ : Matrix I {b : J // b ∉ C} ℝ,
      T₂ = fun a b' => if a ∈ R then M a b'.1 else 0 := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂def⟩ : ∃ U₂ : Matrix {b : J // b ∉ C} J ℝ,
      U₂ = fun b' b => if b = b'.1 then 1 else 0 := ⟨_, rfl⟩
  have hT₀ : ∀ a κ, 0 ≤ extendRows (Subtype.val : R → I) T' a κ := extendRows_nonneg h'.1
  have hU₀ : ∀ κ b, 0 ≤ extendCols (Subtype.val : C → J) U' κ b := extendCols_nonneg h'.2.1
  have hT₁ : ∀ a a', 0 ≤ T₁ a a' := fun a a' => by
    rw [hT₁def]
    simp only
    split_ifs <;> norm_num
  have hU₁ : ∀ a' b, 0 ≤ U₁ a' b := fun a' b => by
    rw [hU₁def]
    exact hM0 _ _
  have hT₂ : ∀ a b', 0 ≤ T₂ a b' := fun a b' => by
    rw [hT₂def]
    simp only
    split_ifs
    · exact hM0 _ _
    · exact le_rfl
  have hU₂ : ∀ b' b, 0 ≤ U₂ b' b := fun b' b => by
    rw [hU₂def]
    simp only
    split_ifs <;> norm_num
  have hN0 := sum_inPart M R C h'
  have hN1 : ∀ a b, ∑ a', T₁ a a' * U₁ a' b = if a ∈ R then 0 else M a b := fun a b => by
    rw [hT₁def, hU₁def]
    exact sum_rowPart M R a b
  have hN2 : ∀ a b, ∑ b', T₂ a b' * U₂ b' b =
      if a ∈ R then (if b ∈ C then 0 else M a b) else 0 := fun a b => by
    rw [hT₂def, hU₂def]
    exact sum_colPart M R C a b
  have hglue := glue_three hω (extendRows (Subtype.val : R → I) T')
    (extendCols (Subtype.val : C → J) U') T₁ U₁ T₂ U₂ hT₀ hU₀ hT₁ hU₁ hT₂ hU₂
    (fun a b => by
      rw [hN0, hN1, hN2]
      by_cases ha : a ∈ R <;> by_cases hb : b ∈ C <;> simp [ha, hb]) M
    (fun a b => by
      rw [hN0, hN1, hN2]
      by_cases ha : a ∈ R <;> by_cases hb : b ∈ C <;> simp [ha, hb])
  -- the part of the submatrix
  have hs0 : seedMass ω (extendRows (Subtype.val : R → I) T')
      (extendCols (Subtype.val : C → J) U') =
        (∑ z, ∑ a ∈ R, ∑ b ∈ C, ω z a b * M a b) *
          seedInfo (fun z => (ω z).submatrix (Subtype.val : R → I) (Subtype.val : C → J))
            T' U' := by
    rw [← mul_seedInfo hω hT₀ hU₀, seedInfo_extend ω hω Subtype.val_injective
      Subtype.val_injective T' U' h'.1 h'.2.1, sum_seedWeight_extend ω Subtype.val_injective
      Subtype.val_injective T' U', sum_seedWeight_of_factorization _ h']
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_coe_sort R]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort C]
    rfl
  -- the rows outside
  have hs1 : seedMass ω T₁ U₁ ≤ (∑ z, ∑ a ∈ Rᶜ, ∑ b, ω z a b * M a b) * log Rᶜ.card := by
    rw [← mul_seedInfo hω hT₁ hU₁, sum_seedWeight]
    have hW : ∑ z, ∑ a, ∑ b, ω z a b * ∑ a', T₁ a a' * U₁ a' b =
        ∑ z, ∑ a ∈ Rᶜ, ∑ b, ω z a b * M a b := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sum_compl_eq_sum_ite R]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ R
      · rw [ite_eq_left ha]
        exact Finset.sum_eq_zero fun b _ => by rw [hN1, ite_eq_left ha, mul_zero]
      · rw [ite_eq_right ha]
        exact Finset.sum_congr rfl fun b _ => by rw [hN1, ite_eq_right ha]
    rw [hW, ← card_subtype_notMem]
    exact mul_le_mul_of_nonneg_left (seedInfo_le_log_card hω hT₁ hU₁)
      (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hω z a b) (hM0 a b))
  -- the columns outside
  have hs2 : seedMass ω T₂ U₂ ≤
      (∑ z, ∑ a ∈ R, ∑ b ∈ Cᶜ, ω z a b * M a b) * log Cᶜ.card := by
    rw [← mul_seedInfo hω hT₂ hU₂, sum_seedWeight]
    have hW : ∑ z, ∑ a, ∑ b, ω z a b * ∑ b', T₂ a b' * U₂ b' b =
        ∑ z, ∑ a ∈ R, ∑ b ∈ Cᶜ, ω z a b * M a b := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sum_mem_eq_sum_ite R]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ R
      · rw [ite_eq_left ha, sum_compl_eq_sum_ite C]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hN2, ite_eq_left ha]
        by_cases hb : b ∈ C
        · rw [ite_eq_left hb, ite_eq_left hb, mul_zero]
        · rw [ite_eq_right hb, ite_eq_right hb]
      · rw [ite_eq_right ha]
        exact Finset.sum_eq_zero fun b _ => by rw [hN2, ite_eq_right ha, mul_zero]
    rw [hW, ← card_subtype_notMem]
    exact mul_le_mul_of_nonneg_left (seedInfo_le_log_card hω hT₂ hU₂)
      (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hω z a b) (hM0 a b))
  rw [hs0] at hglue
  linarith

/-- **Theorem 5.6**, in a corrected form: the removal of rows and columns of a nonnegative
matrix. -/
theorem removal_general (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (R : Finset I)
    (C : Finset J) (hM0 : ∀ a b, 0 ≤ M a b) (hω : ∀ z a b, 0 ≤ ω z a b) :
    (∑ z, ∑ a, ∑ b, ω z a b * M a b) * commonInfoGiven M ω ≤
      (∑ z, ∑ a ∈ R, ∑ b ∈ C, ω z a b * M a b) *
          commonInfoGiven (M.submatrix (Subtype.val : R → I) (Subtype.val : C → J))
            (fun z => (ω z).submatrix Subtype.val Subtype.val) +
        (∑ z, ∑ a ∈ Rᶜ, ∑ b, ω z a b * M a b) * log Rᶜ.card +
        (∑ z, ∑ a ∈ R, ∑ b ∈ Cᶜ, ω z a b * M a b) * log Cᶜ.card +
        (∑ z, ∑ a, ∑ b, ω z a b * M a b) * log 3 := by
  obtain ⟨Win, hWin⟩ : ∃ Win, Win = ∑ z, ∑ a ∈ R, ∑ b ∈ C, ω z a b * M a b := ⟨_, rfl⟩
  have hWin0 : 0 ≤ Win := by
    rw [hWin]
    exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hω z a b) (hM0 a b)
  rw [← hWin]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / (Win + 1) := div_pos hδ (by linarith)
  obtain ⟨k, T', U', h', hlt⟩ := exists_seed_lt
    (M := M.submatrix (Subtype.val : R → I) (Subtype.val : C → J)) (fun a b => hM0 _ _)
    (fun z => (ω z).submatrix Subtype.val Subtype.val) hε
  have hseed := removal_seed M ω R C hM0 hω T' U' h'
  rw [← hWin] at hseed
  have h1 : Win * seedInfo (fun z => (ω z).submatrix (Subtype.val : R → I)
      (Subtype.val : C → J)) T' U' ≤ Win * (commonInfoGiven
        (M.submatrix (Subtype.val : R → I) (Subtype.val : C → J))
        (fun z => (ω z).submatrix Subtype.val Subtype.val) + δ / (Win + 1)) :=
    mul_le_mul_of_nonneg_left hlt.le hWin0
  have h2 : Win * (δ / (Win + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  rw [mul_add] at h1
  linarith

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `c` times `-x/c log (x/c)`. -/
theorem mul_negMulLog_inv_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    c * negMulLog (c⁻¹ * x) = negMulLog x + x * log c := by
  rw [negMulLog_mul, negMulLog, log_inv]
  field_simp
  ring

omit [Fintype I] [Fintype J] [DecidableEq ι] in
/-- A sum over the members of a family that contain an entry, when every entry lies in exactly
`c` members. -/
theorem sum_cover (R : ι → Finset I) (C : ι → Finset J) {c : ℕ}
    (hcov : ∀ a b, (Finset.univ.filter fun i => a ∈ R i ∧ b ∈ C i).card = c) (a : I) (b : J)
    (F : ℝ) : ∑ i, (if a ∈ R i then (if b ∈ C i then F else 0) else 0) = c * F := by
  have e : ∀ i, (if a ∈ R i then (if b ∈ C i then F else 0) else 0) =
      if a ∈ R i ∧ b ∈ C i then F else 0 := fun i => by
    by_cases ha : a ∈ R i <;> by_cases hb : b ∈ C i <;> simp [ha, hb]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_filter, Finset.sum_const, hcov,
    nsmul_eq_mul]

/-- **Families of submatrices, for seeds of the members.** -/
theorem random_seed (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (R : ι → Finset I)
    (C : ι → Finset J) (c : ℕ) (hc : 0 < c) (hω : ∀ z a b, 0 ≤ ω z a b)
    (hcov : ∀ a b, (Finset.univ.filter fun i => a ∈ R i ∧ b ∈ C i).card = c) (k : ι → ℕ)
    (T' : ∀ i, Matrix (R i) (Fin (k i)) ℝ) (U' : ∀ i, Matrix (Fin (k i)) (C i) ℝ)
    (h' : ∀ i, IsNonnegFactorization
      (M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J)) (T' i) (U' i)) :
    c * (∑ z, ∑ a, ∑ b, ω z a b * M a b) *
        (commonInfoGiven M ω + (log c - log (Fintype.card ι))) ≤
      ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
        seedInfo (fun z => (ω z).submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
          (T' i) (U' i) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨T, hTdef⟩ : ∃ T : ∀ i, Matrix I (Fin (k i)) ℝ,
      T = fun i => (c : ℝ)⁻¹ • extendRows (Subtype.val : R i → I) (T' i) := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : ∀ i, Matrix (Fin (k i)) J ℝ,
      U = fun i => extendCols (Subtype.val : C i → J) (U' i) := ⟨_, rfl⟩
  have hT : ∀ i a κ, 0 ≤ T i a κ := fun i a κ => by
    rw [hTdef]
    exact mul_nonneg (inv_pos.mpr hc0).le (extendRows_nonneg (h' i).1 a κ)
  have hU : ∀ i κ b, 0 ≤ U i κ b := fun i κ b => by
    rw [hUdef]
    exact extendCols_nonneg (h' i).2.1 κ b
  have hN : ∀ i a b, ∑ κ, T i a κ * U i κ b =
      (c : ℝ)⁻¹ * (if a ∈ R i then (if b ∈ C i then M a b else 0) else 0) := by
    intro i a b
    rw [← sum_inPart M (R i) (C i) (h' i) a b, Finset.mul_sum, hTdef, hUdef]
    exact Finset.sum_congr rfl fun κ _ => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
  have hM : ∀ a b, M a b = ∑ i, ∑ κ, T i a κ * U i κ b := by
    intro a b
    rw [Finset.sum_congr rfl fun i _ => hN i a b, ← Finset.mul_sum, sum_cover R C hcov,
      ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  have hglue := glue_family hω k T U hT hU M hM
  -- the informations of the parts
  have hs : ∀ i, seedMass ω (T i) (U i) = (c : ℝ)⁻¹ *
      ((∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
        seedInfo (fun z => (ω z).submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
          (T' i) (U' i)) := by
    intro i
    rw [← mul_seedInfo hω (hT i) (hU i)]
    have e1 : seedInfo ω (T i) (U i) = seedInfo (fun z => (ω z).submatrix
        (Subtype.val : R i → I) (Subtype.val : C i → J)) (T' i) (U' i) := by
      rw [← seedInfo_extend ω hω Subtype.val_injective Subtype.val_injective (T' i) (U' i)
        (h' i).1 (h' i).2.1, hTdef, hUdef]
      unfold seedInfo
      rw [seedLaw_smul_left _ _ _ (inv_pos.mpr hc0).ne']
    have e2 : ∑ y, seedWeight ω (T i) (U i) y = (c : ℝ)⁻¹ *
        ∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b := by
      have e3 : ∑ y, seedWeight ω (T i) (U i) y = (c : ℝ)⁻¹ *
          ∑ y, seedWeight ω (extendRows (Subtype.val : R i → I) (T' i))
            (extendCols (Subtype.val : C i → J) (U' i)) y := by
        rw [hTdef, hUdef, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by
          simp only [seedWeight, Matrix.smul_apply, smul_eq_mul]
          ring
      rw [e3, sum_seedWeight_extend ω Subtype.val_injective Subtype.val_injective (T' i) (U' i),
        sum_seedWeight_of_factorization _ (h' i)]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_coe_sort (R i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort (C i)]
      rfl
    rw [e1, e2, mul_assoc]
  -- the entry masses
  have hentry : ∑ i, entryMass ω (fun a b => ∑ κ, T i a κ * U i κ b) =
      entryMass ω M + (∑ z, ∑ a, ∑ b, ω z a b * M a b) * log c := by
    have hpt : ∀ a b z, ∑ i, negMulLog (ω z a b * ∑ κ, T i a κ * U i κ b) =
        negMulLog (ω z a b * M a b) + ω z a b * M a b * log c := by
      intro a b z
      have e : ∀ i, negMulLog (ω z a b * ∑ κ, T i a κ * U i κ b) =
          if a ∈ R i then (if b ∈ C i then negMulLog ((c : ℝ)⁻¹ * (ω z a b * M a b)) else 0)
            else 0 := by
        intro i
        rw [hN]
        by_cases ha : a ∈ R i
        · by_cases hb : b ∈ C i
          · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
            congr 1
            ring
          · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb, mul_zero,
              mul_zero, negMulLog_zero]
        · rw [ite_eq_right ha, ite_eq_right ha, mul_zero, mul_zero, negMulLog_zero]
      rw [Finset.sum_congr rfl fun i _ => e i, sum_cover R C hcov,
        mul_negMulLog_inv_mul hc0]
    unfold entryMass
    rw [Finset.sum_comm]
    have e1 : ∀ a, ∑ i, ∑ b, ∑ z, negMulLog (ω z a b * ∑ κ, T i a κ * U i κ b) =
        ∑ b, ∑ z, (negMulLog (ω z a b * M a b) + ω z a b * M a b * log c) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => hpt a b z
    rw [Finset.sum_congr rfl fun a _ => e1 a]
    simp only [Finset.sum_add_distrib]
    congr 1
    calc ∑ a, ∑ b, ∑ z, ω z a b * M a b * log c =
          ∑ a, ∑ z, ∑ b, ω z a b * M a b * log c :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ z, ∑ a, ∑ b, ω z a b * M a b * log c := Finset.sum_comm
      _ = (∑ z, ∑ a, ∑ b, ω z a b * M a b) * log c := by simp only [Finset.sum_mul]
  rw [hentry, Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum] at hglue
  -- multiply by `c`
  have h1 := mul_le_mul_of_nonneg_left hglue hc0.le
  have h2 : (c : ℝ) * ((c : ℝ)⁻¹ * ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
      seedInfo (fun z => (ω z).submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
        (T' i) (U' i)) = ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
      seedInfo (fun z => (ω z).submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
        (T' i) (U' i) := by
    rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  nlinarith

/-- **Theorem 5.2**: families of submatrices of a nonnegative matrix. -/
theorem random_general (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (R : ι → Finset I)
    (C : ι → Finset J) (c : ℕ) (hc : 0 < c) (hM0 : ∀ a b, 0 ≤ M a b)
    (hω : ∀ z a b, 0 ≤ ω z a b)
    (hcov : ∀ a b, (Finset.univ.filter fun i => a ∈ R i ∧ b ∈ C i).card = c) :
    c * (∑ z, ∑ a, ∑ b, ω z a b * M a b) *
        (commonInfoGiven M ω + (log c - log (Fintype.card ι))) ≤
      ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
        commonInfoGiven (M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
          (fun z => (ω z).submatrix Subtype.val Subtype.val) := by
  obtain ⟨Wi, hWi⟩ : ∃ Wi : ι → ℝ, Wi = fun i => ∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b :=
    ⟨_, rfl⟩
  have hWi0 : ∀ i, 0 ≤ Wi i := fun i => by
    rw [hWi]
    exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hω z a b) (hM0 a b)
  have hsum0 : 0 ≤ ∑ i, Wi i := Finset.sum_nonneg fun i _ => hWi0 i
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / (∑ i, Wi i + 1) := div_pos hδ (by linarith)
  choose k T' U' h' hlt using fun i => exists_seed_lt
    (M := M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J)) (fun a b => hM0 _ _)
    (fun z => (ω z).submatrix Subtype.val Subtype.val) hε
  have hseed := random_seed M ω R C c hc hω hcov k T' U' h'
  have h1 : ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
      seedInfo (fun z => (ω z).submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
        (T' i) (U' i) ≤ ∑ i, (Wi i * commonInfoGiven
          (M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
          (fun z => (ω z).submatrix Subtype.val Subtype.val) + Wi i * (δ / (∑ i, Wi i + 1))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    have e : ∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b = Wi i := by rw [hWi]
    rw [e]
    exact mul_le_mul_of_nonneg_left (hlt i).le (hWi0 i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  have h2 : (∑ i, Wi i) * (δ / (∑ i, Wi i + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e3 : ∑ i, Wi i * commonInfoGiven
      (M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
      (fun z => (ω z).submatrix Subtype.val Subtype.val) =
        ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) * commonInfoGiven
          (M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
          (fun z => (ω z).submatrix Subtype.val Subtype.val) := by
    rw [hWi]
  rw [e3] at h1
  linarith

end Family

end Proof

end Lemmata.CommonInfoUDISJ
