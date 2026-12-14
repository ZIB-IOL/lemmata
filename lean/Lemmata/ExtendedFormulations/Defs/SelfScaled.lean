module

public import Lemmata.ExtendedFormulations.Defs.Rank
public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

/-!
# The self-scaled bound

The self-scaled bound of Fawzi and Parrilo: the least total weight of a decomposition of a matrix
into nonnegative rank-one matrices, each of which is at most the matrix entrywise.
-/

namespace Lemmata.ExtendedFormulations

open scoped ENNReal

variable {I J κ : Type*}

/-- A **dominated decomposition** of `M`: nonnegative weights `w k` and nonnegative rank-one terms
`T i k * U k j`, each at most `M` entrywise, with `M i j = ∑ k, w k * (T i k * U k j)`. -/
def IsDominatedDecomposition [Fintype κ] (M : Matrix I J ℝ) (w : κ → ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ (∀ i k, 0 ≤ T i k) ∧ (∀ k j, 0 ≤ U k j) ∧
    (∀ i j k, T i k * U k j ≤ M i j) ∧ ∀ i j, M i j = ∑ k, w k * (T i k * U k j)

/-- The **self-scaled bound** `τ₊(M)` of Fawzi and Parrilo: the least total weight of a dominated
decomposition of `M`, and `⊤` if there is none. -/
noncomputable def selfScaledBound (M : Matrix I J ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℕ) (w : Fin r → ℝ) (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ)
    (_ : IsDominatedDecomposition M w T U), ENNReal.ofReal (∑ k, w k)

end Lemmata.ExtendedFormulations
