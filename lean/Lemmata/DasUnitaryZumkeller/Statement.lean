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

/-- **Conjecture 3.1 of Das.** If `n` is even and its unitary divisors are balanced, then its
proper unitary divisors are balanced: every even unitary Zumkeller number is a unitary
half-Zumkeller number. -/
def DasConjecture : Prop :=
  ∀ n : ℕ, 0 < n → Even n → Balanced (unitary n) → Balanced ((unitary n).erase n)

/-- The concrete witness, independently of any minimality claim. -/
def CounterexampleValue : Prop :=
  Even 492011520 ∧ Balanced (unitary 492011520) ∧
    ¬ Balanced ((unitary 492011520).erase 492011520)

/-! ### The obstruction in general -/

/-- **The unitary divisors of `2^k · m`.** For odd `m` they are the unitary divisors of `m` and
their multiples by `2^k`. -/
def UnitaryTwoPowMul : Prop :=
  ∀ m k : ℕ, Odd m → unitary (2 ^ k * m) = unitary m ∪ (unitary m).image (2 ^ k * ·)

/-- **The obstruction.** If `m` is odd and `2^k` exceeds the sum of the unitary divisors of
`m`, then the proper unitary divisors of `2^k · m` are not balanced. -/
def NotHalfZumkeller : Prop :=
  ∀ m k : ℕ, Odd m → (∑ d ∈ unitary m, d) < 2 ^ k →
    ¬ Balanced ((unitary (2 ^ k * m)).erase (2 ^ k * m))

/-- **Unitary Zumkeller numbers with a large power of two.** If `m` is odd and `2^k` exceeds
the sum of the unitary divisors of `m`, then the unitary divisors of `2^k · m` are balanced
exactly if those of `m` are. -/
def ZumkellerIff : Prop :=
  ∀ m k : ℕ, Odd m → (∑ d ∈ unitary m, d) < 2 ^ k →
    (Balanced (unitary (2 ^ k * m)) ↔ Balanced (unitary m))

/-- **A family of counterexamples.** If `m` is odd, its unitary divisors are balanced, and
`2^k` exceeds their sum, then `2^k · m` is even, its unitary divisors are balanced and its
proper unitary divisors are not. -/
def CounterexampleFamily : Prop :=
  ∀ m k : ℕ, Odd m → Balanced (unitary m) → (∑ d ∈ unitary m, d) < 2 ^ k →
    Even (2 ^ k * m) ∧ Balanced (unitary (2 ^ k * m)) ∧
      ¬ Balanced ((unitary (2 ^ k * m)).erase (2 ^ k * m))

/-- **Infinitely many counterexamples.** For every `k ≥ 15` the number `2^k · 15015` is even,
its unitary divisors are balanced and its proper unitary divisors are not. -/
def CounterexamplePowers : Prop :=
  ∀ k : ℕ, 15 ≤ k → Even (2 ^ k * 15015) ∧ Balanced (unitary (2 ^ k * 15015)) ∧
    ¬ Balanced ((unitary (2 ^ k * 15015)).erase (2 ^ k * 15015))

/-- **Smaller powers of two.** For `1 ≤ k ≤ 14` the proper unitary divisors of `2^k · 15015`
are balanced, so `k = 15` is the least exponent for which `2^k · 15015` is a counterexample. -/
def SmallerPowersHalf : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 14 → Balanced ((unitary (2 ^ k * 15015)).erase (2 ^ k * 15015))

end Lemmata.DasUnitaryZumkeller
