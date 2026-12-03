module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# The nonnegative rank through bundled factorizations

The factorizations of this entry are constructed summand by summand, in the bundled form
`NonnegativeFactorization` of the entry `extended-formulations-core`. The structure, the
nonnegative rank `nonnegativeRank` of a matrix given as a function of a row and a column, and the
lemmas relating the two are in the core. This file keeps the characterization of the rank as a
statement of this entry.
-/

namespace Lemmata.SpanningTreeMinSplit

open Lemmata.ExtendedFormulations

/-- **The rank through bundled factorizations.** The nonnegative rank is at most `k` exactly when
there is a factorization with `k` summands. -/
theorem nonnegativeRank_le_iff {I J : Type*} {M : I → J → ℝ} {k : ℕ} :
    nonnegativeRank M ≤ (k : ℕ∞) ↔ Nonempty (NonnegativeFactorization M k) :=
  ExtendedFormulations.nonnegativeRank_le_iff

end Lemmata.SpanningTreeMinSplit
