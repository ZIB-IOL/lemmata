module

/- Adapted from the workspace BinaryMatmulRank42 project (Apache-2.0)
for order three, with the auxiliary results restricted to this argument. -/

public import Lemmata.MatmulRank23.Binary.Weight


@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Matrix
open scoped Kronecker

/-- Left and right multiplication by invertible matrices as a permutation
of the matrix space. -/
def mulUnitsEquiv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (l : (Matrix m m F₂)ˣ) (u : (Matrix n n F₂)ˣ) :
    Matrix m n F₂ ≃ Matrix m n F₂ where
  toFun x := l.val * x * u.val
  invFun x := (l⁻¹).val * x * (u⁻¹).val
  left_inv x := by simp [← Matrix.mul_assoc]
  right_inv x := by simp [← Matrix.mul_assoc]

/-- The diagonal canonical representative with the first `r` entries one. -/
def rankDiagonal (n r : ℕ) : Matrix (Fin n) (Fin n) F₂ :=
  Matrix.diagonal fun i => if i.val < r then 1 else 0

/-- All matrices of a fixed rank are physically equivalent to the diagonal
representative, up to applying the same coordinate permutation to both axes. -/
theorem rank_normal_form {n : ℕ} (a : Matrix (Fin n) (Fin n) F₂) :
    ∃ (l u : (Matrix (Fin n) (Fin n) F₂)ˣ) (e : Fin n ≃ Fin n),
      mulUnitsEquiv l u a = (rankDiagonal n a.rank).submatrix e e := by
  obtain ⟨l, u, e, hl, hu, he⟩ := a.exists_rank_normal_form
  let k := Fintype.card (Fin n) - a.rank
  have hn : a.rank + k = n := by
    have hr := a.rank_le_width
    simp [k, Nat.add_sub_of_le hr]
  let f : Fin a.rank ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  refine ⟨hl.unit, hu.unit, e.trans f, ?_⟩
  change l * a * u = _
  rw [he]
  apply Matrix.ext
  intro i j
  change Matrix.fromBlocks 1 0 0 0 (e i) (e j) = rankDiagonal n a.rank (f (e i)) (f (e j))
  generalize e i = p
  generalize e j = q
  cases p <;> cases q <;>
    simp [rankDiagonal, Matrix.diagonal_apply, Matrix.one_apply, f, finSumFinEquiv, Fin.val_natAdd, Fin.val_castAdd]
  all_goals (simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega)

theorem rankDiagonal_kronecker_one {n r : ℕ} (hr : r ≤ n) (k : ℕ) :
    (rankDiagonal n r ⊗ₖ (1 : Matrix (Fin k) (Fin k) F₂)).rank = r * k := by
  classical
  rw [rankDiagonal, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.rank_diagonal]
  let e : {p : Fin n × Fin k // (if p.1.val < r then (1 : F₂) else 0) * 1 ≠ 0} ≃ Fin r × Fin k :=
    { toFun := fun p => (⟨p.val.1.val, by simpa using p.property⟩, p.val.2)
      invFun := fun p => ⟨(p.1.castLE hr, p.2), by simp [p.1.isLt]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (by simp)

theorem rank_kronecker_one {n : ℕ} (a : Matrix (Fin n) (Fin n) F₂) (k : ℕ) :
    (a ⊗ₖ (1 : Matrix (Fin k) (Fin k) F₂)).rank = a.rank * k := by
  apply le_antisymm _ (rank_mul_le_kronecker_one a k)
  obtain ⟨l, u, e, hf⟩ := rank_normal_form a
  let I : Matrix (Fin k) (Fin k) F₂ := 1
  let D := rankDiagonal n a.rank
  have he : a = (l⁻¹).val * D.submatrix e e * (u⁻¹).val := by
    have hg := congrArg (mulUnitsEquiv l u).symm hf
    rw [Equiv.symm_apply_apply] at hg
    exact hg
  have hK : a ⊗ₖ I =
      ((l⁻¹).val ⊗ₖ I) * ((D.submatrix e e) ⊗ₖ I) * ((u⁻¹).val ⊗ₖ I) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [I, Matrix.one_mul]
    rw [← he]
  change (a ⊗ₖ I).rank ≤ _
  rw [hK]
  apply le_trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  have hs : (D.submatrix e e ⊗ₖ I) = (D ⊗ₖ I).submatrix
      (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := rfl
  rw [hs, Matrix.rank_submatrix]
  exact (rankDiagonal_kronecker_one a.rank_le_width k).le

def activeContractionLeft {n r : ℕ} (a c : Fin r → Mat n) (x : Mat n) :
    Matrix (Fin n × Fin n) (active a x) F₂ :=
  fun i s => c s.val (i.2, i.1)

def activeCoefficients {n r : ℕ} (a b : Fin r → Mat n) (x : Mat n) :
    Matrix (active a x) (Fin n × Fin n) F₂ :=
  fun s j => b s.val j

theorem Decomposes.active_matrix_product {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) (x : Mat n) :
    activeContractionLeft a c x * activeCoefficients a b x =
      testMatrix x ⊗ₖ (1 : Matrix (Fin n) (Fin n) F₂) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change (∑ s : active a x, c s.val (i.2, i.1) * b s.val j) = _
  calc
    _ = ∑ s ∈ active a x, c s (i.2, i.1) * b s j :=
      Finset.sum_coe_sort (active a x) _
    _ = ∑ s ∈ active a x, eval (a s) x * b s j * c s (i.2, i.1) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hn : eval (a s) x ≠ 0 := (Finset.mem_filter.mp hs).2
      have hbinary : ∀ t : F₂, t ≠ 0 → t = 1 := by decide
      rw [hbinary _ hn, one_mul, mul_comm]
    _ = ∑ s, eval (a s) x * b s j * c s (i.2, i.1) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ ho
      have hz : eval (a s) x = 0 := by simpa [active] using ho
      simp [hz]
    _ = _ := by
      rw [h.contract]
      simp [Matrix.kroneckerMap, Matrix.one_apply, testMatrix, eq_comm]

/-- The ranks of the two active coefficient matrices satisfy Sylvester's
inequality for the rank of the contraction. -/
theorem Decomposes.active_rank_sum_le {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) (x : Mat n) :
    (activeContractionLeft a c x).rank + (activeCoefficients a b x).rank ≤
      (testMatrix x).rank * n + (active a x).card := by
  have hs := Matrix.rank_mul_ge (activeContractionLeft a c x) (activeCoefficients a b x)
  rw [h.active_matrix_product, rank_kronecker_one, Fintype.card_coe] at hs
  exact hs

theorem Decomposes.weight_ge {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) (x : Mat n) :
    (testMatrix x).rank * n ≤ (active a x).card := by
  have hr := Matrix.rank_mul_le_left (activeContractionLeft a c x) (activeCoefficients a b x)
  rw [h.active_matrix_product, rank_kronecker_one] at hr
  exact hr.trans (by simpa using (activeContractionLeft a c x).rank_le_card_width)

end Lemmata.MatmulRank23.Binary
