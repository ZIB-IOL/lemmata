module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Data.Matrix.Diagonal

@[expose] public section

/-!
# A diagonal matrix for which the printed form of Theorem 5.6 fails

The common information of a diagonal matrix with entries of sum one is the entropy of its
diagonal. For the diagonal matrix with one entry `3/4` and `2048` entries `1/8192`, and for the
submatrix that consists of the entry `3/4`, inequality (14) of the paper would say
`0 ≥ H / 2 - log 3`, where `H ≥ log 8192 / 4` is the entropy of the diagonal. This is false,
because `3^8 < 8192`.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

section Diagonal

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_diagonal (d : I → ℝ) : ∑ a, ∑ b, Matrix.diagonal d a b = ∑ a, d a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · exact Matrix.diagonal_apply_eq d a
  · intro b _ hb
    exact Matrix.diagonal_apply_ne d hb.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem inducedLaw_diagonal {d : I → ℝ} (hd : ∑ a, d a = 1) (a b : I) :
    inducedLaw (Matrix.diagonal d) (a, b) = if a = b then d a else 0 := by
  rw [inducedLaw, sum_diagonal, hd, div_one, Matrix.diagonal_apply]

theorem law_fst_diagonal {d : I → ℝ} (hd : ∑ a, d a = 1) :
    law (inducedLaw (Matrix.diagonal d)) Prod.fst = d := by
  funext a
  rw [law_fst]
  simp only [inducedLaw_diagonal hd]
  rw [Finset.sum_ite_eq]
  simp

theorem law_snd_diagonal {d : I → ℝ} (hd : ∑ a, d a = 1) :
    law (inducedLaw (Matrix.diagonal d)) Prod.snd = d := by
  funext b
  rw [law_snd]
  simp only [inducedLaw_diagonal hd]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [hab]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem entropy_inducedLaw_diagonal {d : I → ℝ} (hd : ∑ a, d a = 1) :
    entropy (inducedLaw (Matrix.diagonal d)) = entropy d := by
  rw [entropy, entropy, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [inducedLaw_diagonal hd]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The row and the column of a diagonal matrix have the entropy of the diagonal as their mutual
information. -/
theorem mutualInfo_diagonal {d : I → ℝ} (hd : ∑ a, d a = 1) :
    mutualInfo (inducedLaw (Matrix.diagonal d)) Prod.fst Prod.snd = entropy d := by
  unfold mutualInfo
  have e : (fun ω : I × I => (ω.1, ω.2)) = id := rfl
  rw [law_fst_diagonal hd, law_snd_diagonal hd, e, law_id, entropy_inducedLaw_diagonal hd]
  ring

end Diagonal

/-- The diagonal with one entry `3/4` and `2048` entries `1/8192`. -/
noncomputable def heavyDiagonal : Option (Fin 2048) → ℝ :=
  fun o => o.elim (3 / 4) fun _ => 1 / 8192

theorem sum_heavyDiagonal : ∑ o, heavyDiagonal o = 1 := by
  rw [Fintype.sum_option]
  simp only [heavyDiagonal, Option.elim_none, Option.elim_some, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem heavyDiagonal_nonneg (o : Option (Fin 2048)) : 0 ≤ heavyDiagonal o := by
  cases o <;> simp only [heavyDiagonal, Option.elim_none, Option.elim_some] <;> norm_num

/-- The entropy of the diagonal is at least `log 8192 / 4`. -/
theorem entropy_heavyDiagonal : log 8192 / 4 ≤ entropy heavyDiagonal := by
  rw [entropy, Fintype.sum_option]
  simp only [heavyDiagonal, Option.elim_none, Option.elim_some, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : 0 ≤ negMulLog (3 / 4 : ℝ) := negMulLog_nonneg (by norm_num) (by norm_num)
  have h2 : negMulLog (1 / 8192 : ℝ) = log 8192 / 8192 := by
    rw [negMulLog, one_div, log_inv]
    ring
  rw [h2]
  push_cast
  linarith

namespace Proof

/-- A diagonal matrix with nonnegative diagonal is nonnegative. -/
theorem diagonal_nonneg {I : Type*} [DecidableEq I] {d : I → ℝ} (hd : ∀ a, 0 ≤ d a) (a b : I) :
    0 ≤ Matrix.diagonal d a b := by
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact hd a
  · exact le_rfl

/-- **Inequality (14) fails.** For the diagonal matrix of `heavyDiagonal` and the submatrix of
its entry `3/4`, the left-hand side of the printed inequality is less than the right-hand
side. -/
theorem removal_printed_fails :
    (∑ a ∈ ({none} : Finset (Option (Fin 2048))), ∑ b ∈ ({none} : Finset (Option (Fin 2048))),
        Matrix.diagonal heavyDiagonal a b) *
      commonInfo ((Matrix.diagonal heavyDiagonal).submatrix
        (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))
        (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))) <
      commonInfo (Matrix.diagonal heavyDiagonal) -
        (∑ a ∈ ({none} : Finset (Option (Fin 2048)))ᶜ, ∑ b, Matrix.diagonal heavyDiagonal a b) *
          entropy (law (inducedLaw (Matrix.diagonal heavyDiagonal)) Prod.fst) -
        (∑ a, ∑ b ∈ ({none} : Finset (Option (Fin 2048)))ᶜ, Matrix.diagonal heavyDiagonal a b) *
          entropy (law (inducedLaw (Matrix.diagonal heavyDiagonal)) Prod.snd) - log 3 := by
  have hd := sum_heavyDiagonal
  have hD0 : ∀ a b, 0 ≤ Matrix.diagonal heavyDiagonal a b :=
    diagonal_nonneg heavyDiagonal_nonneg
  -- the submatrix has common information at most zero
  have hS : commonInfo ((Matrix.diagonal heavyDiagonal).submatrix
      (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))
      (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))) ≤ 0 := by
    have hr : nonnegRank ((Matrix.diagonal heavyDiagonal).submatrix
        (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))
        (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))) ≤
          ((1 : ℕ) : ℕ∞) := by
      have h := Proof.nonnegRank_le_card_rows ((Matrix.diagonal heavyDiagonal).submatrix
        (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048))
        (Subtype.val : ({none} : Finset (Option (Fin 2048))) → Option (Fin 2048)))
        (fun a b => hD0 _ _)
      rwa [Fintype.card_coe, Finset.card_singleton] at h
    have h := commonInfo_le_log_rank _ trivialCondition (fun _ _ _ => zero_le_one) 1 hr
    rw [Nat.cast_one, log_one] at h
    exact h
  -- the weights
  have hin : ∑ a ∈ ({none} : Finset (Option (Fin 2048))),
      ∑ b ∈ ({none} : Finset (Option (Fin 2048))), Matrix.diagonal heavyDiagonal a b = 3 / 4 := by
    rw [Finset.sum_singleton, Finset.sum_singleton, Matrix.diagonal_apply_eq]
    rfl
  have hrow : ∀ a, ∑ b, Matrix.diagonal heavyDiagonal a b = heavyDiagonal a := by
    intro a
    rw [Finset.sum_eq_single a]
    · exact Matrix.diagonal_apply_eq _ a
    · intro b _ hb
      exact Matrix.diagonal_apply_ne _ hb.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hA : ∑ a ∈ ({none} : Finset (Option (Fin 2048)))ᶜ,
      ∑ b, Matrix.diagonal heavyDiagonal a b = 1 / 4 := by
    have h := Finset.sum_add_sum_compl ({none} : Finset (Option (Fin 2048))) heavyDiagonal
    rw [hd, Finset.sum_singleton] at h
    rw [Finset.sum_congr rfl fun a _ => hrow a]
    have h0 : heavyDiagonal none = 3 / 4 := rfl
    linarith
  have hB : ∑ a, ∑ b ∈ ({none} : Finset (Option (Fin 2048)))ᶜ,
      Matrix.diagonal heavyDiagonal a b = 1 / 4 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := ({none} : Finset (Option (Fin 2048)))ᶜ)
      (f := fun a b => Matrix.diagonal heavyDiagonal a b)]
    have hcol : ∀ b, ∑ a, Matrix.diagonal heavyDiagonal a b = heavyDiagonal b := by
      intro b
      rw [Finset.sum_eq_single b]
      · exact Matrix.diagonal_apply_eq _ b
      · intro a _ ha
        exact Matrix.diagonal_apply_ne _ ha
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h := Finset.sum_add_sum_compl ({none} : Finset (Option (Fin 2048))) heavyDiagonal
    rw [hd, Finset.sum_singleton] at h
    rw [Finset.sum_congr rfl fun b _ => hcol b]
    have h0 : heavyDiagonal none = 3 / 4 := rfl
    linarith
  -- the common information of the matrix
  have hM : entropy heavyDiagonal ≤ commonInfo (Matrix.diagonal heavyDiagonal) := by
    rw [← mutualInfo_diagonal hd]
    exact (commonInfo_bounds _ hD0).1
  have hH := entropy_heavyDiagonal
  have hlog : 8 * log 3 < log 8192 := by
    have h8 : (8 : ℝ) * log 3 = log (3 ^ 8) := by
      rw [log_pow]
      norm_num
    rw [h8]
    exact log_lt_log (by norm_num) (by norm_num)
  rw [hin, hA, hB, law_fst_diagonal hd, law_snd_diagonal hd]
  nlinarith

end Proof

end Lemmata.CommonInfoUDISJ
