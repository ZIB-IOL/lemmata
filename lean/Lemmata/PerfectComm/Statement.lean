module

public import Lemmata.PerfectComm.Perfect
public import Lemmata.XCLowerBounds.Defs

/-! The protocol counts bits; the LP statements use the archive's extension complexity
and stable-set polytope, not a surrogate defined by the protocol. -/
@[expose] public section
namespace Lemmata.PerfectComm
open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

/-- On perfect graphs a protocol gives an extension with one sign constraint per vertex
and at most one more per transcript. -/
def ProtocolToExtension : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {b : ℕ},
    Perfect G → Can (game G) b →
    xc (stabPolytope G) ≤ ((Fintype.card α + 2 ^ b : ℕ) : ℕ∞)

/-- The multiplicity protocol and both forms of its exact extension bound. A single
constant works for all finite perfect graphs; only the power form needs `2 ≤ n`. -/
def NearlyLogarithmic : Prop :=
  ∃ C : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}, Perfect G →
    let n := Fintype.card α
    let L := Nat.log 2 n + 1
    let J := Nat.log 2 L + 1
    Can (game G) (C * L * J^2) ∧
      xc (stabPolytope G) ≤ ((n + 2^(C * L * J^2) : ℕ) : ℕ∞) ∧
      (2 ≤ n → xc (stabPolytope G) ≤ ((n^(C * J^2) : ℕ) : ℕ∞))

/-- The prediction protocol gives a second explicit bound at every order. -/
def PerfectXcBound : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}, Perfect G →
    xc (stabPolytope G) ≤ ((Fintype.card α + 2 ^ bits (Fintype.card α) : ℕ) : ℕ∞)

/-- Uniform little-o saving in the exponent, expressed without real logarithms. -/
def PerfectXcSaving : Prop :=
  ∀ q : ℕ, ∃ N : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α},
    Perfect G → N ≤ Fintype.card α →
    xc (stabPolytope G) ^ q ≤ ((Fintype.card α ^ Nat.log 2 (Fintype.card α) : ℕ) : ℕ∞)

end Lemmata.PerfectComm
