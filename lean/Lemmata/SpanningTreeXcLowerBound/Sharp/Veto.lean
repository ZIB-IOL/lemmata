module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Events

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two hub stars have not supplied a zero in this row family. -/
def Veto (A : Finset V → Prop) (X : Finset V) (b a t : V) : Prop :=
  (∀ S, A S → S ⊆ X → b ∈ S → a ∈ S ∧ t ∉ S) ∧
  (∀ S, A S → a ∈ S → (∀ v ∈ S, v = a ∨ v ∉ X) → False)

/-- All sufficiently dense singleton, pair and triple links can be completed in each
of the two sampled colors, even avoiding one forbidden vertex. -/
def Ready (A : Finset V → Prop) (Y : Finset V) (z : ℝ) : Prop :=
  ∀ (I : Finset V), I.card ≤ 3 → ∀ v : V,
    ∀ q ∈ ({z, 2*z, 4*z} : Finset ℝ), 1/128 ≤ density A q I →
      Extends A I (Y.erase v) ∧ Extends A I (Yᶜ.erase v)

end Lemmata.SpanningTreeXcLowerBound.Sharp
