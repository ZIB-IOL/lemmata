module

/- Adapted from the workspace BinaryMatmulRank42 project (Apache-2.0)
for order three, with the auxiliary results restricted to this argument. -/

public import Lemmata.MatmulRank23.Binary.Evaluation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open scoped Kronecker

set_option maxHeartbeats 800000

/-- The active summands of a test in one factor. -/
def active {n r : ℕ} (a : Fin r → Mat n) (x : Mat n) : Finset (Fin r) :=
  Finset.univ.filter fun s => eval (a s) x ≠ 0

def testMatrix {n : ℕ} (x : Mat n) : Matrix (Fin n) (Fin n) F₂ :=
  fun i j => x (i, j)

theorem rank_mul_le_kronecker_one {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix m m F₂) (k : ℕ) :
    A.rank * k ≤ (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) F₂)).rank := by
  obtain ⟨V, U, e, _, _, h⟩ := A.exists_rank_normal_form
  let I : Matrix (Fin k) (Fin k) F₂ := 1
  let f : Fin A.rank × Fin k → m × Fin k :=
    fun p => (e.symm (Sum.inl p.1), p.2)
  have he : (((V * A * U) ⊗ₖ I).submatrix f f) = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.submatrix_apply, Matrix.kronecker_apply, h, Matrix.submatrix_apply]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
      simp [I, Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Prod.ext_iff, h₁, h₂]
  have hl := Matrix.rank_submatrix_le ((V * A * U) ⊗ₖ I) f f
  rw [he, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hl
  have hm : (V * A * U) ⊗ₖ I = ((V ⊗ₖ I) * (A ⊗ₖ I)) * (U ⊗ₖ I) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [I]
  rw [hm] at hl
  exact hl.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end Lemmata.MatmulRank23.Binary
