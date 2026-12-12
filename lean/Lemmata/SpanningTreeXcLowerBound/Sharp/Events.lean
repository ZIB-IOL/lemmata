module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Tags

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The non-extending labels. -/
def weakLabels (A : Finset V → Prop) (z : ℝ) (a b : V) : Finset V :=
  Finset.univ.filter fun v => ¬triple A z a b v

/-- The row part left after removing the two hubs. -/
def WithHubs (a b : V) (R : Finset V) : Finset V := insert a (insert b R)

/-- A sufficient description of all possible captures; it need not be exact. -/
def Capture (A : Finset V → Prop) (X : Finset V) (z : ℝ) (b a t : V) (R : Finset V) : Prop :=
  Live A X z b a t ∧ A (WithHubs a b R)

/-- An increasing necessary event for captures avoiding the listed labels. -/
def Request (A : Finset V → Prop) (X : Finset V) (z : ℝ) (k U : ℕ) (b a t : V)
    (Y : Finset V) : Prop :=
  Live A X z b a t ∧ (missing A X b).card ≤ U ∧ Small A X U ∧
  ∃ R ⊆ Y, a ∉ R ∧ b ∉ R ∧ R ⊆ X ∧ A (WithHubs a b R) ∧
    Disjoint R (link A z b a) ∧ (rich A z a b ∨ k ≤ 100 * (R ∩ weakLabels A z a b).card)

/-- The failures discarded before invoking the increasing-event bound. -/
def Failure (A : Finset V → Prop) (X : Finset V) (z : ℝ) (k U : ℕ) (b a t : V)
    (R : Finset V) : Prop :=
  Capture A X z b a t R ∧ (U < (missing A X b).card ∨ ¬Small A X U ∨
    (¬rich A z a b ∧ 100 * (R ∩ weakLabels A z a b).card < k))

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
