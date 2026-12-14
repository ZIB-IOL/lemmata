module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Matrices

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-- A fractional rectangle cover of the positive support. The index type is finite;
weights count only once, regardless of how many positive entries a rectangle covers. -/
structure FractionalCover {I J : Type} (M : Matrix I J ℝ) (K : Type) [Fintype K] where
  rows : K → Set I
  cols : K → Set J
  wt : K → ℝ
  nonneg : ∀ k, 0 ≤ wt k
  positive : ∀ k, ∀ i ∈ rows k, ∀ j ∈ cols k, 0 < M i j
  cover : ∀ i j, 0 < M i j → 1 ≤ ∑ k, {k | i ∈ rows k ∧ j ∈ cols k}.indicator wt k

/-- The total weight of the rectangles. -/
noncomputable def FractionalCover.cost {I J K : Type} [Fintype K] {M : Matrix I J ℝ}
    (C : FractionalCover M K) : ℝ := ∑ k, C.wt k

end Lemmata.SpanningTreeXcLowerBound
