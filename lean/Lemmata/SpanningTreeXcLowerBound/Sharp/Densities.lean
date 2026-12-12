module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Matrices

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Probability of a family under independent sampling at rate `p`. -/
def prob (p : ℝ) (F : Finset V → Prop) : ℝ :=
  ∑ s, if F s then Cap.bias p s else 0

/-- Some row extends the prescribed vertices using only elements of `Y`. -/
def Extends (A : Finset V → Prop) (I Y : Finset V) : Prop :=
  ∃ S, A S ∧ I ⊆ S ∧ S ⊆ I ∪ Y

/-- Probability of completing a prescribed set to a row. -/
def density (A : Finset V → Prop) (p : ℝ) (I : Finset V) : ℝ :=
  prob p (Extends A I)

/-- Restrict a family to rows in the available ground. -/
def onGround (A : Finset V → Prop) (G : Finset V) (S : Finset V) : Prop := A S ∧ S ⊆ G

/-- An eligible vertex has a sparse link. -/
def eligible (A : Finset V → Prop) (z : ℝ) (a : V) : Prop := density A (4*z) {a} < 1/128

/-- A robust pair. -/
def pair (A : Finset V → Prop) (z : ℝ) (a b : V) : Prop :=
  a ≠ b ∧ 1/64 ≤ density A (2*z) {a,b}

/-- A robust triple. -/
def triple (A : Finset V → Prop) (z : ℝ) (a b v : V) : Prop :=
  a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ 1/32 ≤ density A z {a,b,v}

/-- Neighbors in the link graph at `b`. -/
def link (A : Finset V → Prop) (z : ℝ) (b a : V) : Finset V :=
  Finset.univ.filter fun v => pair A z a v ∧ triple A z a b v

/-- Pairs for which a robust extension need not be charged to a link neighbor. -/
def exceptional (A : Finset V → Prop) (z : ℝ) (a b : V) : Prop :=
  pair A z a b ∨ ∃ v, triple A z a b v ∧ ¬pair A z a v

/-- A pair for which many triples are robust. -/
def rich (A : Finset V → Prop) (z : ℝ) (a b : V) : Prop :=
  Fintype.card V ≤ 2 * (Finset.univ.filter (triple A z a b)).card

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
