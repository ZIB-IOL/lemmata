module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Fractional

@[expose] public section

/-! Proof-free statements of the refinements. All logarithms are natural. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit

/-- The subtour matrix restricted to the columns of radius at most two. -/
noncomputable def shallowSubtourMatrix (n : ℕ) :
    Matrix (Subtour n) {T : Tree n // RadiusTwo T} ℝ :=
  fun S T => subtourMatrix n S T.val

/-- The fractional-cover lower bound. -/
noncomputable def sharpBound (n : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * (Real.log n - 60 * Real.log (Real.log n) - 105)

/-- All fractional covers, even with only radius-two columns, pay the stated price.
There is a cover of the whole subtour matrix with the matching leading term. -/
def SharpFractionalCover : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (∀ (K : Type) [Fintype K] (C : FractionalCover (shallowSubtourMatrix n) K),
      sharpBound n ≤ C.cost) ∧
    (∃ (K : Type) (_ : Fintype K) (C : FractionalCover (subtourMatrix n) K),
      C.cost ≤ (n.choose 2 : ℝ) * (harmonic (n-2) : ℝ))

/-- The lower estimate holds for the self-scaled bound on the subtour matrix. -/
def SharpSelfScaled : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal (sharpBound n) ≤ selfScaledBound (subtourMatrix n)

/-- The leading lower coefficient is one in front of `choose n 2 * log n`. -/
def SharpRankXc : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (⌈sharpBound n⌉₊ : ℕ∞) ≤ nonnegativeRank (subtourMatrix n) ∧
    (⌈sharpBound n⌉₊ : ℕ∞) ≤ nonnegativeRank (fullSlack n) ∧
    (⌈sharpBound n⌉₊ : ℕ∞) ≤ xc (spanningTreePolytope (Fin n))

/-- The price of a single layer. `k` counts the vertices in addition to the two hubs. -/
noncomputable def singleLayerBound (n k : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * (Real.log k - 34 * Real.log (Real.log n) - 105)

/-- Integral rectangle cover and rank, uniformly in the size of one layer, even
on trees of radius at most two. The upper endpoint is written without division. -/
def SingleLayerLower : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
    Real.log n ^ 40 ≤ (k : ℝ) → (k : ℝ) * Real.log n ^ 20 ≤ n →
    (⌈singleLayerBound n k⌉₊ : ℕ∞) ≤ rectangleCoverNumber (support (shallowLayerMatrix n (k+2))) ∧
    (⌈singleLayerBound n k⌉₊ : ℕ∞) ≤ nonnegativeRank (shallowLayerMatrix n (k+2))

/-- In particular, any polynomial size strictly between constant and linear already
costs a logarithmic factor in addition to `choose n 2`. -/
def PolynomialLayerLower : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ᶠ n : ℕ in Filter.atTop,
    (⌈(n.choose 2 : ℝ) * (α * Real.log n - 34 * Real.log (Real.log n) - 107)⌉₊ : ℕ∞) ≤
      nonnegativeRank (shallowLayerMatrix n ⌊(n : ℝ) ^ α⌋₊)

/-- One layer already recovers the full leading lower coefficient, with a smaller
log-log loss for rank and extension complexity than the fractional-cover proof. -/
def LargeSingleLayerLower : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    let A := shallowLayerMatrix n (⌊(n : ℝ) / Real.log n ^ 20⌋₊ + 2)
    (⌈(n.choose 2 : ℝ) * (Real.log n - 54 * Real.log (Real.log n) - 106)⌉₊ : ℕ∞) ≤
      rectangleCoverNumber (support A) ∧
    rectangleCoverNumber (support A) ≤ nonnegativeRank A ∧
    nonnegativeRank A ≤ nonnegativeRank (subtourMatrix n) ∧
    nonnegativeRank (subtourMatrix n) ≤ nonnegativeRank (fullSlack n) ∧
    nonnegativeRank (fullSlack n) ≤ xc (spanningTreePolytope (Fin n))

/-- In contrast, the self-scaled bound on a single layer is at most quadratic,
even with all tree columns. -/
def SingleLayerSelfScaledUpper : Prop :=
  ∀ n s : ℕ, 2 ≤ s → s < n →
    selfScaledBound (layerMatrix n s) ≤ ENNReal.ofReal (Real.exp 1 * n * ((n:ℝ)-1))

end Lemmata.SpanningTreeXcLowerBound
