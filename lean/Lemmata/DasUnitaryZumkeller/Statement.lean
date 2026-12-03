module

public import Mathlib.Data.Finset.NatDivisors

@[expose] public section

namespace Lemmata.DasUnitaryZumkeller

open Finset
open scoped BigOperators Pointwise

/-- Positive divisors relatively prime to their complementary divisor. -/
def unitary (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => Nat.Coprime d (n / d))

/-- A partition into two nonempty parts with equal sum. -/
def Balanced (s : Finset ℕ) : Prop :=
  ∃ a : Finset ℕ, a ⊆ s ∧ a.Nonempty ∧ (s \ a).Nonempty ∧
    (∑ x ∈ a, x) = ∑ x ∈ s \ a, x

def DasConjecture : Prop :=
  ∀ n : ℕ, 0 < n → Even n → Balanced (unitary n) → Balanced ((unitary n).erase n)

/-- The concrete witness, independently of any minimality claim. -/
def CounterexampleValue : Prop :=
  Even 492011520 ∧ Balanced (unitary 492011520) ∧
    ¬ Balanced ((unitary 492011520).erase 492011520)

end Lemmata.DasUnitaryZumkeller
