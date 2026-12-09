module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.SpanningTreeMinSplit.Main
public import Mathlib.NumberTheory.Harmonic.Defs

@[expose] public section

/-!
# Statements: a superquadratic lower bound for the spanning tree polytope

The claims of this entry, without proofs. The extension complexity `xc` and the spanning tree
polytope `spanningTreePolytope` are those of the core entry `extended-formulations-core`; the full
slack matrix `fullSlack` (subtour and nonnegativity rows against all spanning trees) is that of
the entry `spanning-tree-min-split`.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit

/-- The explicit lower bound `⌊ C(n,2) · (⌊log₂ n / 4⌋ - 3) / 25 ⌋`. Division and subtraction are
those of the natural numbers, and `Nat.log 2 n` is `⌊log₂ n⌋`. -/
def explicitBound (n : ℕ) : ℕ := n.choose 2 * (Nat.log 2 n / 4 - 3) / 25

/-- **Superquadratic extension complexity, explicit form.** For `n ≥ 2^20`, every extended
formulation of the spanning tree polytope of the complete graph on `n` vertices has at least
`explicitBound n` inequalities. -/
def XcLowerBoundExplicit : Prop :=
  ∀ n : ℕ, 2 ^ 20 ≤ n → (explicitBound n : ℕ∞) ≤ xc (spanningTreePolytope (Fin n))

/-- **Superquadratic extension complexity.** There is an absolute constant `c > 0` such that for
all sufficiently large `n`, every extended formulation of the spanning tree polytope of the
complete graph on `n` vertices has at least `c n² log n` inequalities. -/
def XcLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ((⌈c * (n : ℝ) ^ 2 * Real.log n⌉₊ : ℕ) : ℕ∞) ≤ xc (spanningTreePolytope (Fin n))

/-- **Superquadratic nonnegative rank, explicit form.** For `n ≥ 2^20`, the nonnegative rank of
the full spanning tree slack matrix is at least `explicitBound n`. -/
def RankLowerBoundExplicit : Prop :=
  ∀ n : ℕ, 2 ^ 20 ≤ n → (explicitBound n : ℕ∞) ≤ nonnegativeRank (fullSlack n)

/-- **Superquadratic nonnegative rank.** The nonnegative rank of the full spanning tree slack
matrix is at least `c n² log n` for an absolute constant `c > 0` and all sufficiently large
`n`. -/
def RankLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ((⌈c * (n : ℝ) ^ 2 * Real.log n⌉₊ : ℕ) : ℕ∞) ≤ nonnegativeRank (fullSlack n)

/-- **Rank and extension complexity.** For `n ≥ 3` the nonnegative rank of the full spanning tree
slack matrix is at most the extension complexity of the spanning tree polytope. -/
def RankLeXc : Prop :=
  ∀ n : ℕ, 3 ≤ n → nonnegativeRank (fullSlack n) ≤ xc (spanningTreePolytope (Fin n))

/-- The binomial weight `P[Z = k]` of a random variable `Z ~ Bin(N, γ)`. -/
noncomputable def binomWeight (N k : ℕ) (γ : ℝ) : ℝ := (N.choose k : ℝ) * γ ^ k * (1 - γ) ^ (N - k)

/-- **Binomial moments.** For `Z ~ Bin(N, γ)` with `0 < γ ≤ 1` and `s ∈ ℝ`:
`E[s^Z] = (1 - γ + γ s)^N`, `E[1/((Z+1)(Z+2))] ≤ 1/((N+1)(N+2)γ²)` and
`E[1/((Z+1)(Z+2)(Z+3))] ≤ 1/((N+1)(N+2)(N+3)γ³)`; the expectations are written as sums over
`k = 0, …, N` with the weights `binomWeight N k γ`. -/
def BinomialMoments : Prop :=
  ∀ (N : ℕ) {γ : ℝ}, 0 < γ → γ ≤ 1 → ∀ s : ℝ,
    (∑ k ∈ Finset.range (N + 1), binomWeight N k γ * s ^ k) = (1 - γ + γ * s) ^ N ∧
    (∑ k ∈ Finset.range (N + 1), binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * γ ^ 2) ∧
    (∑ k ∈ Finset.range (N + 1),
        binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)))
      ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * γ ^ 3)

/-- The subtour slack matrix `M_n`: rows are the sets `S` with `2 ≤ |S| < n`, columns the spanning
trees of `K_n`, and the entry is the slack `|S| - 1 - |E(T) ∩ E(S)|` of the subtour inequality. -/
noncomputable def subtourMatrix (n : ℕ) : Matrix (Subtour n) (Tree n) ℝ :=
  fun S T => subtourSlack T S.val

/-- **The self-scaled bound, explicit lower bound.** For `n ≥ 2^20` the self-scaled bound of the
subtour slack matrix is at least `C(n,2) · (⌊log₂ n / 4⌋ - 3) / 25`. -/
def SelfScaledLowerExplicit : Prop :=
  ∀ n : ℕ, 2 ^ 20 ≤ n →
    ENNReal.ofReal (((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ) / 25) ≤
      selfScaledBound (subtourMatrix n)

/-- **The self-scaled bound, explicit upper bound.** For `n ≥ 2` the self-scaled bound of the subtour
slack matrix is at most `n (n - 1) H_{n-2}`, where `H_k` is the `k`-th harmonic number. -/
def SelfScaledUpperExplicit : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    selfScaledBound (subtourMatrix n) ≤
      ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ))

/-- **The self-scaled bound is `Θ(n² log n)`.** There are absolute constants `0 < c ≤ C` such that
for all sufficiently large `n` the self-scaled bound of the subtour slack matrix lies between
`c n² log n` and `C n² log n`. -/
def SelfScaledTheta : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ENNReal.ofReal (c * (n : ℝ) ^ 2 * Real.log n) ≤ selfScaledBound (subtourMatrix n) ∧
      selfScaledBound (subtourMatrix n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 2 * Real.log n)

end Lemmata.SpanningTreeXcLowerBound
