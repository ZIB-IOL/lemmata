module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Parameters
public import Lemmata.SpanningTreeXcLowerBound.Proof.Matching

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def Independent (H : V → Finset V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ v ∈ X, v ∉ H a

def graphScore (H : V → Finset V) (X : Finset V) : ℝ :=
  ∑ a ∈ X, if H a ⊆ X ∧ Independent H (X.erase a) then ((H a).card : ℝ) else 0

/-- The nontrivial implications at vertex `b` on the large ground. -/
def forced (A : Finset V → Prop) (X : Finset V) (b : V) : Finset V :=
  (X.erase b).filter fun a => ∀ S, A S → S ⊆ X → b ∈ S → a ∈ S

/-- Vertices excluded from every row through `b` on the large ground. -/
def missing (A : Finset V → Prop) (X : Finset V) (b : V) : Finset V :=
  X.filter fun t => ∀ S, A S → S ⊆ X → b ∈ S → t ∉ S

/-- All implications admit a small vertex cover. -/
def Small (A : Finset V → Prop) (X : Finset V) (U : ℕ) : Prop :=
  ∃ C : Finset V, C.card ≤ 8*U ∧ ∀ b ∈ X, ∀ a ∈ forced A X b, b ∈ C ∨ a ∈ C

/-- These conditions must hold for a rectangle to capture a planted entry. -/
def Live (A : Finset V → Prop) (X : Finset V) (z : ℝ) (b a t : V) : Prop :=
  a ∈ forced A X b ∧ t ∈ missing A X b ∧ eligible A z a ∧ eligible A z b ∧
  link A z b a ⊆ X ∧ Independent (link A z b) (X.erase a)

/-- Ordered spines will be summed in the order `b,a,t`. -/
def Valid (X : Finset V) (b a t : V) : Prop :=
  b ∈ X ∧ a ∈ X ∧ t ∈ X ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t

/-- The weight allowed for a non-neighbor capture at a small tag. -/
def penalty (A : Finset V → Prop) (X : Finset V) (z p : ℝ) (U : ℕ) (b a t : V) : ℝ :=
  if Live A X z b a t ∧ (missing A X b).card ≤ U ∧ Small A X U then
    if 3 ≤ (forced A X b).card then (4*p)^((forced A X b).card - 1)
    else if rich A z a b then p*U
    else if exceptional A z a b then 10000*(p/z)
    else 10^10*(p/z)^2
  else 0

/-- The number of proposed labels with tag at most `U`, counting multiplicities. -/
def listSize (A : Finset V → Prop) (X : Finset V) (z : ℝ) (U : ℕ) (b a t : V) : ℝ :=
  if Live A X z b a t ∧ (missing A X b).card ≤ U then ((link A z b a).card : ℝ) else 0

/-- Masked reciprocal tag. -/
def tagCost (A : Finset V → Prop) (X : Finset V) (z : ℝ) (b a t : V) : ℝ :=
  if Live A X z b a t then ((link A z b a).card : ℝ) / (missing A X b).card else 0

/-- Total over distinct ordered spines on `X`. -/
def spineSum (X : Finset V) (f : V → V → V → ℝ) : ℝ :=
  ∑ b ∈ X, ∑ a ∈ X, ∑ t ∈ X, if Valid X b a t then f b a t else 0

/-- Sum of link-graph scores, prior to choosing the small hub and middle vertex. -/
def score (A : Finset V → Prop) (X : Finset V) (z : ℝ) : ℝ :=
  ∑ b ∈ X, graphScore (link A z b) X

/-- Families surviving the preliminary star tests. -/
def Trimmed (A : Finset V → Prop) (z : ℝ) : Prop :=
  8 * (Finset.univ.filter (fun v => ¬eligible A z v)).card ≤ Fintype.card V

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
