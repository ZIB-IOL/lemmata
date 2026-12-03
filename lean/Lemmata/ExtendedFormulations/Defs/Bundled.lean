module

public import Lemmata.ExtendedFormulations.Defs.Rank

@[expose] public section

/-!
# Nonnegative factorizations in bundled form

A nonnegative factorization `M = T U` with `k` columns of `T` is a sum of `k` nonnegative matrices
of rank one. Several entries construct their factorizations summand by summand. For them the
factorization is a structure that carries the `k` functions on the rows, the `k` functions on the
columns, their nonnegativity and the equation, and the matrix is a function of a row and a column.
`Proof/Bundled.lean` relates this form to the nonnegative factorizations and the nonnegative rank
of `Defs/Rank.lean`.
-/

namespace Lemmata.ExtendedFormulations

open scoped BigOperators

/-- A nonnegative factorization with `k` rank-one summands, in bundled form: a family of `k`
nonnegative functions on the rows and a family of `k` nonnegative functions on the columns whose
products add up to `M`. These are the two factors of a nonnegative factorization in the sense of
`IsNonnegFactorization`, indexed by `Fin k`. -/
structure NonnegativeFactorization {I J : Type*} (M : I → J → ℝ) (k : ℕ) where
  left : Fin k → I → ℝ
  right : Fin k → J → ℝ
  left_nonneg : ∀ l i, 0 ≤ left l i
  right_nonneg : ∀ l j, 0 ≤ right l j
  reconstruct : ∀ i j, M i j = ∑ l, left l i * right l j

/-- The nonnegative rank of a matrix that is given as a function of a row and a column. It is
`nonnegRank`: the least number of summands of a nonnegative factorization, with the value
infinity if there is no factorization. -/
noncomputable abbrev nonnegativeRank {I J : Type*} (M : I → J → ℝ) : ℕ∞ :=
  nonnegRank (M : Matrix I J ℝ)

end Lemmata.ExtendedFormulations
