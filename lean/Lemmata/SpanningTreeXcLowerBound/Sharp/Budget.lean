module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Veto

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The probability allowance for seeing a proposed label while avoiding the tag. -/
def kernel (A : Finset V → Prop) (X : Finset V) (z p : ℝ) (b a t : V) : ℝ :=
  if Live A X z b a t then ((link A z b a).card:ℝ)*p*(1-p)^((missing A X b).card-1) else 0

/-- A common ground for the remaining families. -/
structure Prepared {n r : ℕ} (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n))
    (L z : ℝ) : Prop where
  size : (3/4-2/L)*(n:ℝ) ≤ X.card
  trimmed : ∀ i, Trimmed (A i) z
  budget : (∑ i, score (A i) X z) ≤ (2*(3/4:ℝ)^3+1/L) * n * r

/-- A row available on the spine. -/
def Fits (X : Finset V) (b a t : V) (R : Finset V) : Prop :=
  R ⊆ X ∧ a ∉ R ∧ b ∉ R ∧ t ∉ R

/-- Both counting arguments use a common interval of natural indices. -/
def PriceInterval (D W : ℕ) (u : ℝ) : Prop :=
  1 ≤ D ∧ D ≤ W ∧ u ≤ Real.log W - Real.log D - 2

/-- The generic conclusion after summing and telescoping. -/
def Paid (n r : ℕ) (L m u : ℝ) : Prop :=
  ((3/4:ℝ)^3-10/L) * (n:ℝ)^3 * m * u ≤ (2*(3/4:ℝ)^3+1/L) * n * r

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
