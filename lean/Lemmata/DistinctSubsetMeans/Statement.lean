module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Distinct subset means

Javier Múgica's sequence A259544, https://oeis.org/A259544.
We use rational means and subsets of an interval. Compare the formulation
by sturdy4days using cross multiplication in the natural numbers,
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a259544.lean.
-/

namespace Lemmata.DistinctSubsetMeans

open Finset Filter Topology

-- DOCS_BEGIN_STATEMENT
/-- The arithmetic mean, used only on nonempty sets. -/
def mean (u : Finset ℕ) : ℚ := (↑(u.sum id) : ℚ) / u.card

/-- Two nonempty subsets of the same set can share a mean only if they coincide. -/
def hasDistinctMeans (s : Finset ℕ) : Prop :=
  Set.InjOn mean {u | u ⊆ s ∧ u.Nonempty}

/-- Can we choose n labels from 1 through m with the required property? -/
def admissible (n m : ℕ) : Prop :=
  ∃ s ∈ powersetCard n (Icc 1 m), hasDistinctMeans s

/-- The least possible upper bound on the labels. -/
noncomputable def a (n : ℕ) : ℕ := sInf (Set.ofPred (admissible n))

def LowerBound : Prop :=
  ∀ n : ℕ, 1 < n →
    2 * ((n : ℤ) - 1) * ((4 : ℤ) ^ (n - 1) - 1) ≤ 3 * (n : ℤ) ^ 2 * (a n - 1 : ℤ) ^ 2

def UpperBound : Prop :=
  ∀ d : ℕ, 0 < d → a (d ^ 2) ≤ 2 ^ (d ^ 2) * (d + 1) ^ (5 * d)

def RootLimit : Prop :=
  Tendsto (fun n : ℕ => (a n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 2)

/-- The uniform strict bound in OEIS A259545 with minimum fixed at one. -/
def EndpointBound : Prop :=
  ∀ n M : ℕ, 2 ≤ n → 4^(n-1) ≤ M+1 →
    ∃ s ∈ powersetCard n (Icc 1 M), 1 ∈ s ∧ M ∈ s ∧ hasDistinctMeans s
-- DOCS_END_STATEMENT

end Lemmata.DistinctSubsetMeans
