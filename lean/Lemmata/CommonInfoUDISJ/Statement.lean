module

public import Lemmata.CommonInfoUDISJ.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Common information and unique disjointness: statements

The statements of the entry, as propositions. Entropies and the common information are in nats,
so the bounds of the paper, which are in bits, appear with the factor `log 2`.
-/

namespace Lemmata.CommonInfoUDISJ

open Lemmata.ExtendedFormulations
open scoped Pointwise

universe u v w x

/-! ### Entropy and Hellinger distance -/

/-- **Lin's inequality.** The entropy of a coin with bias `p`, in nats, is at most
`2 log 2 · √(p (1 - p))`. -/
def LinInequality : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → Real.binEntropy p ≤ 2 * Real.log 2 * √(p * (1 - p))

/-- **Entropy of a bit.** For a random bit `S` and a random variable `Y`, the conditional entropy
of `S` given `Y` is at most `2 log 2 · ∑ √(P[S = 0, Y = k] · P[S = 1, Y = k])`. -/
def EntropyHellinger : Prop :=
  ∀ {Ω : Type u} {K : Type v} [Fintype Ω] [Fintype K] (P : Ω → ℝ) (S : Ω → Bool) (Y : Ω → K),
    (∀ ω, 0 ≤ P ω) →
      condEntropy P S Y ≤ 2 * Real.log 2 *
        ∑ k, √(law P (fun ω => (S ω, Y ω)) (false, k) * law P (fun ω => (S ω, Y ω)) (true, k))

/-- **Mutual information and Hellinger distance.** For a uniform random bit `S` and a random
variable `Y`, the mutual information of `S` and `Y` is at least `log 2` times the squared
Hellinger distance of the conditional distributions of `Y` given `S = 0` and given `S = 1`. -/
def MutualInfoHellinger : Prop :=
  ∀ {Ω : Type u} {K : Type v} [Fintype Ω] [Fintype K] (P : Ω → ℝ) (S : Ω → Bool) (Y : Ω → K),
    IsDistribution P → law P S false = 1 / 2 →
      Real.log 2 * hellingerSq (law (condOn P (S ⁻¹' {false})) Y)
        (law (condOn P (S ⁻¹' {true})) Y) ≤ mutualInfo P S Y

/-- **Cut and paste.** Let `M = T U` be a nonnegative factorization. For rows `a₁`, `a₂` and
columns `b₁`, `b₂`, the sum over the terms `k` of the factorization of
`√(T a₁ k · U k b₁ · T a₂ k · U k b₂)` does not change when `b₁` and `b₂` are exchanged, and it
is at most `√(M a₁ b₂ · M a₂ b₁)`. If the entries `M a₁ b₁` and `M a₂ b₂` are positive, the
conditional distributions `k ↦ T a k · U k b / M a b` of the seed given `(a₁, b₁)` and given
`(a₂, b₂)` have squared Hellinger distance at least
`1 - √(M a₁ b₂ · M a₂ b₁ / (M a₁ b₁ · M a₂ b₂))`. -/
def CutAndPaste : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} [Fintype K] (M : Matrix I J ℝ) (T : Matrix I K ℝ)
    (U : Matrix K J ℝ), IsNonnegFactorization M T U → ∀ (a₁ a₂ : I) (b₁ b₂ : J),
      ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) =
          ∑ k, √(T a₁ k * U k b₂ * (T a₂ k * U k b₁)) ∧
        ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) ≤ √(M a₁ b₂ * M a₂ b₁) ∧
        (0 < M a₁ b₁ → 0 < M a₂ b₂ →
          1 - √(M a₁ b₂ * M a₂ b₁ / (M a₁ b₁ * M a₂ b₂)) ≤
            hellingerSq (fun k => T a₁ k * U k b₁ / M a₁ b₁)
              fun k => T a₂ k * U k b₂ / M a₂ b₂)

/-! ### Unique disjointness -/

/-- **Common information of unique disjointness.** Let `M` be a nonnegative matrix whose rows
and columns are the subsets of an `n`-element set, with entries `1` on disjoint pairs and `1 - ε`
on pairs with exactly one common element; the other entries are arbitrary. Then the common
information of `M` given the condition of unique disjointness is at least `log 2 · ε · n / 8`
nats, that is `ε n / 8` bits. -/
def CommonInfoGivenUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ) (ε : ℝ),
    (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = 1) →
    (∀ a b, (a ∩ b).card = 1 → M a b = 1 - ε) →
      Real.log 2 * ε * Fintype.card α / 8 ≤ commonInfoGiven M (udisjCondition α)

/-- **Nonnegative rank of shifted unique disjointness.** Let `M` be a nonnegative matrix whose
rows and columns are the subsets of an `n`-element set, with entries `ρ > 0` on disjoint pairs
and `ρ - 1` on pairs with exactly one common element. Then the nonnegative rank of `M` is at
least `2 ^ (n / (8 ρ))`: every natural number below this bound is below the rank. -/
def NonnegRankShiftedUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ) (ρ : ℝ),
    0 < ρ → (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = ρ) →
    (∀ a b, (a ∩ b).card = 1 → M a b = ρ - 1) →
      ∀ k : ℕ, (k : ℝ) < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) → (k : ℕ∞) < nonnegRank M

/-- **Approximations of the correlation polytope.** For `ρ ≥ 1` and an `n`-element set, every
polyhedron between the correlation polytope and the dilate by `ρ` of its relaxation has extension
complexity at least `2 ^ (n / (8 ρ)) - 1`. -/
def XcCorDilate : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (ρ : ℝ), 1 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
      (k : ℕ∞) < xcPair (corPolytope α) (ρ • corRelaxation α)

/-! ### Robustness: submatrices of unique disjointness -/

/-- **The mass of two families.** For families `𝒜` of row sets and `ℬ` of column sets, the
number of the triples of a set `c` of coins, a row set `a ∈ 𝒜` and a column set `b ∈ ℬ` with `a`
disjoint from `c` and `b ⊆ c` is `4^n` times the mass of the two families. The mass of all row
sets and all column sets is one. -/
def UdisjMassSpec : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    (∀ 𝒜 ℬ : Finset (Finset α), ∑ c : Finset α, ∑ a ∈ 𝒜, ∑ b ∈ ℬ, udisjCondition α c a b =
      4 ^ Fintype.card α * udisjMass 𝒜 ℬ) ∧
    udisjMass (Finset.univ : Finset (Finset α)) Finset.univ = 1

/-- **Common information of submatrices of unique disjointness.** Let `𝒜` and `ℬ` be families of
subsets of an `n`-element set with positive mass `p`, and let `M` be a nonnegative matrix with
the rows `𝒜` and the columns `ℬ`, with entries `1` on disjoint pairs and `1 - ε` on pairs with
exactly one common element, where `ε ≤ 1`. Then the common information of `M` given the
condition of unique disjointness is at least `log 2 · ε · n / 8 + log p` nats. -/
def CommonInfoSubmatrixUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (M : Matrix 𝒜 ℬ ℝ)
    (ε : ℝ), ε ≤ 1 → (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a.1 b.1 → M a b = 1) →
    (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) → 0 < udisjMass 𝒜 ℬ →
      Real.log 2 * ε * Fintype.card α / 8 + Real.log (udisjMass 𝒜 ℬ) ≤
        commonInfoGiven M fun c => (udisjCondition α c).submatrix Subtype.val Subtype.val

/-- **Nonnegative rank of submatrices of shifted unique disjointness.** Let `𝒜` and `ℬ` be
families of subsets of an `n`-element set with mass `p`, and let `M` be a nonnegative matrix
with the rows `𝒜` and the columns `ℬ`, with entries `ρ ≥ 1` on disjoint pairs and `ρ - 1` on
pairs with exactly one common element. Then the nonnegative rank of `M` is at least
`p · 2 ^ (n / (8 ρ))`: every natural number below this bound is below the rank. -/
def NonnegRankSubmatrixUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (M : Matrix 𝒜 ℬ ℝ)
    (ρ : ℝ), 1 ≤ ρ → (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a.1 b.1 → M a b = ρ) →
    (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1) →
      ∀ k : ℕ, (k : ℝ) < udisjMass 𝒜 ℬ * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
        (k : ℕ∞) < nonnegRank M

/-- **The mass after a homogeneous removal.** If at most a `δr`-fraction of the row sets of
every size is missing in `𝒜` and at most a `δc`-fraction of the column sets of every size is
missing in `ℬ`, the mass of the two families is at least `1 - δr - δc`. -/
def MassHomogeneous : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (δr δc : ℝ),
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k) →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) →
      1 - δr - δc ≤ udisjMass 𝒜 ℬ

/-- **Homogeneous removal of rows and columns.** Let `M` be a nonnegative matrix on families
`𝒜` and `ℬ` of subsets of an `n`-element set, with entries `ρ ≥ 1` on disjoint pairs and `ρ - 1`
on pairs with exactly one common element. If at most a `δr`-fraction of the row sets of every
size and at most a `δc`-fraction of the column sets of every size are missing, the nonnegative
rank of `M` is at least `(1 - δr - δc) · 2 ^ (n / (8 ρ))`. -/
def RemovalHomogeneous : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (M : Matrix 𝒜 ℬ ℝ)
    (ρ δr δc : ℝ), 1 ≤ ρ → (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a.1 b.1 → M a b = ρ) →
    (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1) →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k) →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) →
      ∀ k : ℕ, (k : ℝ) < (1 - δr - δc) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
        (k : ℕ∞) < nonnegRank M

/-- **Homogeneous removal of rows and columns, as printed.** In the situation of
`RemovalHomogeneous`, with `0 ≤ δr < 1` and `0 ≤ δc < 1`, the nonnegative rank of `M` is at
least `2 ^ ((1 / (8 ρ) - (δr + δc)) n) / 3`. -/
def RemovalHomogeneousPrinted : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (M : Matrix 𝒜 ℬ ℝ)
    (ρ δr δc : ℝ), 1 ≤ ρ → 0 ≤ δr → δr < 1 → 0 ≤ δc → δc < 1 → (∀ a b, 0 ≤ M a b) →
    (∀ a b, Disjoint a.1 b.1 → M a b = ρ) → (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1) →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k) →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) →
      ∀ k : ℕ, (k : ℝ) < 2 ^ ((1 / (8 * ρ) - (δr + δc)) * Fintype.card α) / 3 →
        (k : ℕ∞) < nonnegRank M

/-- **The mass of the sets of a fixed size.** The mass of the family of all sets with `k`
elements, taken for the rows and for the columns, is `C(n, k) · C(n - k, k) / 2^(n + 2k)`. For
families `𝒜` and `ℬ` of sets with `k` elements in which at most a `δr`-fraction and a
`δc`-fraction of all such sets are missing, the mass is at least `1 - δr - δc` times this
number. For `n = 4k` the number is at least `1 / ((4k + 1) (2k + 1))`. -/
def MassFixedSize : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ),
    udisjMass (Finset.powersetCard k (Finset.univ : Finset α))
        (Finset.powersetCard k Finset.univ) =
      (Fintype.card α).choose k * ((Fintype.card α - k).choose k *
        (1 / 2) ^ (Fintype.card α + k + k)) ∧
    (∀ (𝒜 ℬ : Finset (Finset α)) (δr δc : ℝ), 𝒜 ⊆ Finset.powersetCard k Finset.univ →
      ℬ ⊆ Finset.powersetCard k Finset.univ →
      ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
        δr * (Fintype.card α).choose k →
      ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
        δc * (Fintype.card α).choose k →
        (1 - δr - δc) * ((Fintype.card α).choose k * ((Fintype.card α - k).choose k *
          (1 / 2) ^ (Fintype.card α + k + k))) ≤ udisjMass 𝒜 ℬ) ∧
    (Fintype.card α = 4 * k → 1 ≤ ((4 * k + 1) * (2 * k + 1) : ℝ) *
      udisjMass (Finset.powersetCard k (Finset.univ : Finset α))
        (Finset.powersetCard k Finset.univ))

/-- **Forgetting a condition.** The common information of a nonnegative matrix given a
condition is at most its common information given the event whose weight is the sum of the
weights of the condition: conditioning on a random variable that depends only on the row and
the column does not increase the information of a seed. -/
def CommonInfoForget : Prop :=
  ∀ {Λ : Type u} {I : Type v} {J : Type w} [Fintype Λ] [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ), (∀ a b, 0 ≤ M a b) → (∀ z a b, 0 ≤ ω z a b) →
      commonInfoGiven M ω ≤
        commonInfoGiven M fun _ : Unit => (fun a b => ∑ z, ω z a b : Matrix I J ℝ)

/-- **Sets of a fixed size.** Let `2k ≤ n`, and let `M` be a nonnegative matrix whose rows and
columns are the subsets with `k` elements of an `n`-element set, with entries `1` on disjoint
pairs and `1 - ε` on pairs with exactly one common element, where `ε ≤ 1`. Then the common
information of `M` given the event that the row and the column are disjoint is at least
`log 2 · ε · n / 8 + log (C(n, k) · C(n - k, k) / 2^(n + 2k))` nats. -/
def CommonInfoFixedSize : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ)
    (M : Matrix (Finset.powersetCard k (Finset.univ : Finset α))
      (Finset.powersetCard k (Finset.univ : Finset α)) ℝ) (ε : ℝ),
    2 * k ≤ Fintype.card α → ε ≤ 1 → (∀ a b, 0 ≤ M a b) →
    (∀ a b, Disjoint a.1 b.1 → M a b = 1) → (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) →
      Real.log 2 * ε * Fintype.card α / 8 + Real.log ((Fintype.card α).choose k *
          ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k))) ≤
        commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val

/-- **Sets of size `n / 4`.** For `n = 4k`, in the situation of `CommonInfoFixedSize`, the
common information is at least `log 2 · ε · n / 8 - log ((n + 1) (n / 2 + 1))` nats. -/
def CommonInfoQuarter : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ)
    (M : Matrix (Finset.powersetCard k (Finset.univ : Finset α))
      (Finset.powersetCard k (Finset.univ : Finset α)) ℝ) (ε : ℝ),
    Fintype.card α = 4 * k → ε ≤ 1 → (∀ a b, 0 ≤ M a b) →
    (∀ a b, Disjoint a.1 b.1 → M a b = 1) → (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) →
      Real.log 2 * ε * Fintype.card α / 8 - Real.log ((4 * k + 1) * (2 * k + 1)) ≤
        commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val

/-- **Removal of rows and columns of a fixed size.** Let `𝒜` and `ℬ` be families of subsets
with `k` elements of an `n`-element set in which at most a `δr`-fraction and a `δc`-fraction of
all such sets are missing, and let `M` be a nonnegative matrix on `𝒜 × ℬ` with entries `ρ ≥ 1`
on disjoint pairs and `ρ - 1` on pairs with exactly one common element. Then the nonnegative
rank of `M` is at least
`(1 - δr - δc) · C(n, k) · C(n - k, k) / 2^(n + 2k) · 2 ^ (n / (8 ρ))`. -/
def RemovalFixedSize : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ) (𝒜 ℬ : Finset (Finset α))
    (M : Matrix 𝒜 ℬ ℝ) (ρ δr δc : ℝ), 𝒜 ⊆ Finset.powersetCard k Finset.univ →
    ℬ ⊆ Finset.powersetCard k Finset.univ → 1 ≤ ρ → (∀ a b, 0 ≤ M a b) →
    (∀ a b, Disjoint a.1 b.1 → M a b = ρ) → (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1) →
    ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose k →
    ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose k →
      ∀ r : ℕ, (r : ℝ) < (1 - δr - δc) * ((Fintype.card α).choose k *
          ((Fintype.card α - k).choose k * (1 / 2) ^ (Fintype.card α + k + k))) *
            2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) → (r : ℕ∞) < nonnegRank M

/-- **Families of submatrices.** Let `(𝒜 i, ℬ i)`, for `i` in a finite set, be families of
subsets of an `n`-element set such that every disjoint pair of a row set and a column set lies
in `𝒜 i × ℬ i` for at least a `γ`-fraction of the indices `i`. For every `i` let `M i` be a
nonnegative matrix on `𝒜 i × ℬ i` with entries `ρ ≥ 1` on disjoint pairs and `ρ - 1` on pairs
with exactly one common element, of nonnegative rank at most `r i`. Then the average of the
numbers `r i` is at least `γ · 2 ^ (n / (8 ρ))`. -/
def RandomSubmatrices : Prop :=
  ∀ {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Fintype ι]
    (𝒜 ℬ : ι → Finset (Finset α)) (M : ∀ i, Matrix (𝒜 i) (ℬ i) ℝ) (ρ γ : ℝ) (r : ι → ℕ),
    1 ≤ ρ → (∀ i a b, 0 ≤ M i a b) → (∀ i a b, Disjoint a.1 b.1 → M i a b = ρ) →
    (∀ i a b, (a.1 ∩ b.1).card = 1 → M i a b = ρ - 1) →
    (∀ a b : Finset α, Disjoint a b →
      γ * Fintype.card ι ≤ ((Finset.univ.filter fun i => a ∈ 𝒜 i ∧ b ∈ ℬ i).card : ℝ)) →
    (∀ i, nonnegRank (M i) ≤ r i) →
      γ * Fintype.card ι * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ ∑ i, (r i : ℝ)

/-- **Random submatrices, uniform distribution.** Let `M` be a nonnegative matrix whose rows
and columns are the subsets of an `n`-element set, with entries `ρ ≥ 1` on disjoint pairs and
`ρ - 1` on pairs with exactly one common element. For every family `𝒜` of `R` row sets and
every family `ℬ` of `C` column sets let `r 𝒜 ℬ` be a natural number that is at least the
nonnegative rank of the submatrix of `M` with these rows and columns. Then the sum of the
numbers `r 𝒜 ℬ` is at least `(R / 2^n) (C / 2^n) · 2 ^ (n / (8 ρ))` times the number
`C(2^n, R) · C(2^n, C)` of these submatrices. -/
def RandomSubmatricesUniform : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ) (ρ : ℝ)
    (R C : ℕ) (r : Finset (Finset α) → Finset (Finset α) → ℕ),
    1 ≤ ρ → (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = ρ) →
    (∀ a b, (a ∩ b).card = 1 → M a b = ρ - 1) →
    (∀ 𝒜 ℬ : Finset (Finset α), 𝒜.card = R → ℬ.card = C →
      nonnegRank (M.submatrix (Subtype.val : 𝒜 → Finset α) (Subtype.val : ℬ → Finset α)) ≤
        r 𝒜 ℬ) →
      (R : ℝ) * C / 4 ^ Fintype.card α * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) *
          (((2 ^ Fintype.card α).choose R : ℝ) * ((2 ^ Fintype.card α).choose C : ℝ)) ≤
        ∑ 𝒜 ∈ Finset.powersetCard R (Finset.univ : Finset (Finset α)),
          ∑ ℬ ∈ Finset.powersetCard C (Finset.univ : Finset (Finset α)), (r 𝒜 ℬ : ℝ)

/-- **Submatrices without disjoint pairs.** If no row set of `𝒜` is disjoint from a column set
of `ℬ`, then `|𝒜| · |ℬ| ≤ 4^(n - 1)`. -/
def NoDisjointPairs : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)),
    (∀ a ∈ 𝒜, ∀ b ∈ ℬ, ¬Disjoint a b) → 4 * (𝒜.card * ℬ.card) ≤ 4 ^ Fintype.card α

/-- **The correlation polytope and its relaxation for families.** For the family of all
subsets, the correlation polytope of the family is the correlation polytope and the relaxation
by the family is its relaxation. -/
def CorOnUniv : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    corPolytopeOn (Finset.univ : Finset (Finset α)) = corPolytope α ∧
      corRelaxationOn (Finset.univ : Finset (Finset α)) = corRelaxation α

/-- **Approximations of the correlation polytope for families.** Let `ℬ` be a family of subsets
of an `n`-element set, for the vertices, and `𝒜` a family, for the inequalities, with mass `p`.
For `ρ ≥ 1`, every polyhedron between the correlation polytope of `ℬ` and the dilate by `ρ` of
the relaxation by `𝒜` has extension complexity at least `p · 2 ^ (n / (8 ρ)) - 1`. -/
def XcCorFamilies : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (ρ : ℝ), 1 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 < udisjMass 𝒜 ℬ * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
      (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜)

/-- **Approximations of the correlation polytope after the removal of vertices and
inequalities.** If at most a `δr`-fraction of the inequalities of the sets of every size is
missing in `𝒜` and at most a `δc`-fraction of the vertices of the sets of every size is missing
in `ℬ`, the extension complexity of the pair is at least
`(1 - δr - δc) · 2 ^ (n / (8 ρ)) - 1`. -/
def XcCorRemoval : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) (ρ δr δc : ℝ), 1 ≤ ρ →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k) →
    (∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) →
      ∀ k : ℕ, (k : ℝ) + 1 < (1 - δr - δc) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
        (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜)

/-- **Approximations of the correlation polytope for the sets of a fixed size.** For the
vertices and the inequalities of the sets with `j` elements and `ρ ≥ 1`, the extension
complexity of the pair is at least `C(n, j) · C(n - j, j) / 2^(n + 2j) · 2 ^ (n / (8 ρ)) - 1`. -/
def XcCorFixedSize : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (j : ℕ) (ρ : ℝ), 1 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 < (Fintype.card α).choose j * ((Fintype.card α - j).choose j *
        (1 / 2) ^ (Fintype.card α + j + j)) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
      (k : ℕ∞) < xcPair (corPolytopeOn (Finset.powersetCard j (Finset.univ : Finset α)))
        (ρ • corRelaxationOn (Finset.powersetCard j (Finset.univ : Finset α)))

/-- **Approximations of the correlation polytope after the removal of vertices and
inequalities of a fixed size.** Let `𝒜` and `ℬ` be families of sets with `j` elements in which
at most a `δr`-fraction and a `δc`-fraction of all such sets are missing. Then the extension
complexity of the pair is at least
`(1 - δr - δc) · C(n, j) · C(n - j, j) / 2^(n + 2j) · 2 ^ (n / (8 ρ)) - 1`. -/
def XcCorRemovalFixedSize : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (j : ℕ) (𝒜 ℬ : Finset (Finset α))
    (ρ δr δc : ℝ), 𝒜 ⊆ Finset.powersetCard j Finset.univ →
    ℬ ⊆ Finset.powersetCard j Finset.univ → 1 ≤ ρ →
    ((Finset.powersetCard j (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose j →
    ((Finset.powersetCard j (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose j →
      ∀ k : ℕ, (k : ℝ) + 1 < (1 - δr - δc) * ((Fintype.card α).choose j *
          ((Fintype.card α - j).choose j * (1 / 2) ^ (Fintype.card α + j + j))) *
            2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
        (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜)

/-! ### Sets of a fixed size near `n / 4` -/

/-- **A lower bound for binomial coefficients.** For `m ≤ n`,
`2^n · exp (-(2m - n)² / n) ≤ (n + 1) · C(n, m)`. -/
def BinomialLowerBound : Prop :=
  ∀ n m : ℕ, m ≤ n →
    (2 : ℝ) ^ n * Real.exp (-((2 * (m : ℝ) - n) ^ 2 / n)) ≤ (n + 1) * (n.choose m : ℝ)

/-- **The mass of the sets of a fixed size, a lower bound.** For `2k ≤ n` the mass of the
family of all sets with `k` elements, taken for the rows and for the columns, is at least
`exp (-(4k - n)² / n) / ((n + 1) (2k + 1))`. -/
def MassNearQuarter : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ), 2 * k ≤ Fintype.card α →
    Real.exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) ≤
      ((Fintype.card α + 1) * (2 * k + 1) : ℝ) *
        udisjMass (Finset.powersetCard k (Finset.univ : Finset α))
          (Finset.powersetCard k Finset.univ)

/-- **Sets of a fixed size near `n / 4`.** In the situation of `CommonInfoFixedSize`, the common
information is at least `log 2 · ε · n / 8 - (4k - n)² / n - log ((n + 1) (2k + 1))` nats. -/
def CommonInfoNearQuarter : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ)
    (M : Matrix (Finset.powersetCard k (Finset.univ : Finset α))
      (Finset.powersetCard k (Finset.univ : Finset α)) ℝ) (ε : ℝ),
    2 * k ≤ Fintype.card α → ε ≤ 1 → (∀ a b, 0 ≤ M a b) →
    (∀ a b, Disjoint a.1 b.1 → M a b = 1) → (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = 1 - ε) →
      Real.log 2 * ε * Fintype.card α / 8 -
          ((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α +
            Real.log ((Fintype.card α + 1) * (2 * k + 1))) ≤
        commonInfoGiven M fun u => (disjointCondition α u).submatrix Subtype.val Subtype.val

/-- **Removal of rows and columns of a fixed size near `n / 4`.** In the situation of
`RemovalFixedSize` with `2k ≤ n`, the nonnegative rank of `M` is at least
`(1 - δr - δc) · exp (-(4k - n)² / n) / ((n + 1) (2k + 1)) · 2 ^ (n / (8 ρ))`. -/
def RemovalNearQuarter : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ) (𝒜 ℬ : Finset (Finset α))
    (M : Matrix 𝒜 ℬ ℝ) (ρ δr δc : ℝ), 2 * k ≤ Fintype.card α →
    𝒜 ⊆ Finset.powersetCard k Finset.univ →
    ℬ ⊆ Finset.powersetCard k Finset.univ → 1 ≤ ρ → (∀ a b, 0 ≤ M a b) →
    (∀ a b, Disjoint a.1 b.1 → M a b = ρ) → (∀ a b, (a.1 ∩ b.1).card = 1 → M a b = ρ - 1) →
    ((Finset.powersetCard k (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose k →
    ((Finset.powersetCard k (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose k →
      ∀ r : ℕ, (r : ℝ) < (1 - δr - δc) *
          (Real.exp (-((4 * (k : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
            ((Fintype.card α + 1) * (2 * k + 1))) *
              2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) → (r : ℕ∞) < nonnegRank M

/-- **Approximations of the correlation polytope for the sets of a fixed size near `n / 4`.**
For the vertices and the inequalities of the sets with `j` elements, `2j ≤ n` and `ρ ≥ 1`, the
extension complexity of the pair is at least
`exp (-(4j - n)² / n) / ((n + 1) (2j + 1)) · 2 ^ (n / (8 ρ)) - 1`. -/
def XcCorNearQuarter : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (j : ℕ) (ρ : ℝ), 2 * j ≤ Fintype.card α → 1 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 <
        Real.exp (-((4 * (j : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
          ((Fintype.card α + 1) * (2 * j + 1)) * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
      (k : ℕ∞) < xcPair (corPolytopeOn (Finset.powersetCard j (Finset.univ : Finset α)))
        (ρ • corRelaxationOn (Finset.powersetCard j (Finset.univ : Finset α)))

/-- **Approximations of the correlation polytope after the removal of vertices and
inequalities of a fixed size near `n / 4`.** In the situation of `XcCorRemovalFixedSize` with
`2j ≤ n`, the extension complexity of the pair is at least
`(1 - δr - δc) · exp (-(4j - n)² / n) / ((n + 1) (2j + 1)) · 2 ^ (n / (8 ρ)) - 1`. -/
def XcCorRemovalNearQuarter : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (j : ℕ) (𝒜 ℬ : Finset (Finset α))
    (ρ δr δc : ℝ), 2 * j ≤ Fintype.card α → 𝒜 ⊆ Finset.powersetCard j Finset.univ →
    ℬ ⊆ Finset.powersetCard j Finset.univ → 1 ≤ ρ →
    ((Finset.powersetCard j (Finset.univ : Finset α) \ 𝒜).card : ℝ) ≤
      δr * (Fintype.card α).choose j →
    ((Finset.powersetCard j (Finset.univ : Finset α) \ ℬ).card : ℝ) ≤
      δc * (Fintype.card α).choose j →
      ∀ k : ℕ, (k : ℝ) + 1 < (1 - δr - δc) *
          (Real.exp (-((4 * (j : ℝ) - Fintype.card α) ^ 2 / Fintype.card α)) /
            ((Fintype.card α + 1) * (2 * j + 1))) *
              2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
        (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜)

/-! ### Submatrices of arbitrary nonnegative matrices -/

/-- **Removal of rows and columns of a nonnegative matrix.** Let `M` be a nonnegative matrix
with a condition `ω`, and let `R` be a set of rows and `C` a set of columns. With the weights
`ω z a b * M a b` of the triples of a value of the condition, a row and a column, the total
weight times the common information of `M` is at most the weight of `R × C` times the common
information of the submatrix on `R × C`, plus the weight of the rows outside `R` times the
logarithm of their number, plus the weight of the entries with the row in `R` and the column
outside `C` times the logarithm of the number of the columns outside `C`, plus the total weight
times `log 3`. -/
def RemovalGeneral : Prop :=
  ∀ {Λ : Type u} {I : Type v} {J : Type w} [Fintype Λ] [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (R : Finset I) (C : Finset J),
    (∀ a b, 0 ≤ M a b) → (∀ z a b, 0 ≤ ω z a b) →
      (∑ z, ∑ a, ∑ b, ω z a b * M a b) * commonInfoGiven M ω ≤
        (∑ z, ∑ a ∈ R, ∑ b ∈ C, ω z a b * M a b) *
            commonInfoGiven (M.submatrix (Subtype.val : R → I) (Subtype.val : C → J))
              (fun z => (ω z).submatrix Subtype.val Subtype.val) +
          (∑ z, ∑ a ∈ Rᶜ, ∑ b, ω z a b * M a b) * Real.log Rᶜ.card +
          (∑ z, ∑ a ∈ R, ∑ b ∈ Cᶜ, ω z a b * M a b) * Real.log Cᶜ.card +
          (∑ z, ∑ a, ∑ b, ω z a b * M a b) * Real.log 3

/-- **The printed form of the removal theorem fails.** There are a nonnegative matrix `M` whose
entries sum to one, a set `R` of rows and a set `C` of columns for which inequality (14) of the
paper fails for the trivial condition: with the row `A` and the column `B` of the induced
distribution and the submatrix `S` on `R × C`,
`P[A ∈ R, B ∈ C] · C[S] < C[M] - P[A ∉ R] · H[A] - P[B ∉ C] · H[B] - log 3`. -/
def RemovalPrintedFails : Prop :=
  ∃ (M : Matrix (Option (Fin 2048)) (Option (Fin 2048)) ℝ)
    (R C : Finset (Option (Fin 2048))), (∀ a b, 0 ≤ M a b) ∧ ∑ a, ∑ b, M a b = 1 ∧
      (∑ a ∈ R, ∑ b ∈ C, M a b) * commonInfo (M.submatrix
          (Subtype.val : R → Option (Fin 2048)) (Subtype.val : C → Option (Fin 2048))) <
        commonInfo M -
          (∑ a ∈ Rᶜ, ∑ b, M a b) * entropy (law (inducedLaw M) Prod.fst) -
          (∑ a, ∑ b ∈ Cᶜ, M a b) * entropy (law (inducedLaw M) Prod.snd) - Real.log 3

/-- **Families of submatrices of a nonnegative matrix.** Let `M` be a nonnegative matrix with a
condition `ω`, and let `(R i, C i)`, for `i` in a finite set with `m` elements, be sets of rows
and of columns such that every entry lies in `R i × C i` for exactly `c ≥ 1` indices `i`. Then
the sum over `i` of the weight of `R i × C i` times the common information of the submatrix on
`R i × C i` is at least `c` times the total weight times the common information of `M` plus
`log c - log m`. In terms of the random submatrix whose probability is proportional to its
weight, the expected common information is at least the common information of `M` plus the
logarithm of the fraction `c / m`. -/
def RandomGeneral : Prop :=
  ∀ {Λ : Type u} {I : Type v} {J : Type w} {ι : Type x} [Fintype Λ] [Fintype I] [Fintype J]
    [Fintype ι] [DecidableEq I] [DecidableEq J] [DecidableEq ι] (M : Matrix I J ℝ)
    (ω : Λ → Matrix I J ℝ) (R : ι → Finset I) (C : ι → Finset J) (c : ℕ), 0 < c →
    (∀ a b, 0 ≤ M a b) → (∀ z a b, 0 ≤ ω z a b) →
    (∀ a b, (Finset.univ.filter fun i => a ∈ R i ∧ b ∈ C i).card = c) →
      c * (∑ z, ∑ a, ∑ b, ω z a b * M a b) *
          (commonInfoGiven M ω + (Real.log c - Real.log (Fintype.card ι))) ≤
        ∑ i, (∑ z, ∑ a ∈ R i, ∑ b ∈ C i, ω z a b * M a b) *
          commonInfoGiven (M.submatrix (Subtype.val : R i → I) (Subtype.val : C i → J))
            (fun z => (ω z).submatrix Subtype.val Subtype.val)

/-! ### Approximate fooling sets -/

/-- **Entropy and square roots.** The entropy of a distribution `p` on a finite set is at most
`log 2` times the sum of `√(p i · p j)` over the ordered pairs of distinct points. For two points
this is Lin's inequality. -/
def EntropySqrt : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (p : ι → ℝ), IsDistribution p →
    entropy p ≤ Real.log 2 * ∑ i, ∑ j, if i = j then 0 else √(p i * p j)

/-- **Mutual information of a uniform random variable.** Let `Z` be uniform on `m` values and
`Y` a random variable with finitely many values, and let `Y_i` be the distribution of `Y` given
`Z = i`. Then `I[Z; Y] ≥ log m - (log 2 / m) · ∑ (1 - h²(Y_i; Y_j))`, the sum over the ordered
pairs of distinct values. -/
def MutualInfoUniform : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {K : Type w} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype K]
    (P : Ω → ℝ) (Z : Ω → ι) (Y : Ω → K), IsDistribution P →
    (∀ i, law P Z i = 1 / Fintype.card ι) →
      Real.log (Fintype.card ι) - Real.log 2 / Fintype.card ι *
          ∑ i, ∑ j, (if i = j then 0 else
            1 - hellingerSq (law (condOn P (Z ⁻¹' {i})) Y) (law (condOn P (Z ⁻¹' {j})) Y)) ≤
        mutualInfo P Z Y

/-- **The information-theoretic fooling set method.** Let `(a i, b i)`, for `i` in a nonempty
finite set with `m` elements, be entries of a matrix `M` with positive values. If the nonnegative
rank of `M` is at most `r`, then
`log m - (log 2 / m) · ∑ √(M (a i) (b j) · M (a j) (b i) / (M (a i) (b i) · M (a j) (b j)))`,
with the sum over the ordered pairs of distinct indices, is at most `log r`. -/
def FoolingSetInfo : Prop :=
  ∀ {I : Type u} {J : Type v} {ι : Type w} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix I J ℝ) (a : ι → I) (b : ι → J), (∀ i, 0 < M (a i) (b i)) →
    ∀ r : ℕ, nonnegRank M ≤ r →
      Real.log (Fintype.card ι) - Real.log 2 / Fintype.card ι *
          ∑ i, ∑ j, (if i = j then 0 else
            √(M (a i) (b j) * M (a j) (b i) / (M (a i) (b i) * M (a j) (b j)))) ≤
        Real.log r

/-- **Fooling sets and shifts.** Let `(a i, b i)` be a fooling set of `m ≥ 2` entries of a
matrix `M`: the entries are at least `δm > 0`, and for two different indices one of the two
crossed entries `M (a i) (b j)`, `M (a j) (b i)` vanishes while both are at most `δp`, where
`δm ≤ 2 δp`. Let `0 < α < m` and `0 ≤ x ≤ δm² / δp · (log₂ (m / α) / (m - 1))²`. Then the shift
of `M` by `x` has nonnegative rank at least `α`: every natural number below `α` is below the
rank. -/
def FoolingSetShift : Prop :=
  ∀ {I : Type u} {J : Type v} {ι : Type w} [Fintype ι] [DecidableEq ι] (M : Matrix I J ℝ)
    (a : ι → I) (b : ι → J) (δm δp x α : ℝ), 2 ≤ Fintype.card ι → 0 < δm → δm ≤ 2 * δp →
    (∀ i, δm ≤ M (a i) (b i)) → (∀ i j, i ≠ j → M (a i) (b j) ≤ δp) →
    (∀ i j, i ≠ j → M (a i) (b j) = 0 ∨ M (a j) (b i) = 0) → 0 ≤ x → 0 < α →
    α < Fintype.card ι →
    x ≤ δm ^ 2 / δp * (Real.logb 2 (Fintype.card ι / α) / (Fintype.card ι - 1)) ^ 2 →
      ∀ k : ℕ, (k : ℝ) < α → (k : ℕ∞) < nonnegRank (fun i j => M i j + x : Matrix I J ℝ)

/-- **Fooling sets and shifts by rows.** Let `(a i, b i)` be a fooling set of `m ≥ 2` entries of
a matrix `M` as in `FoolingSetShift`, and let the row `i` of `M` be shifted by `y i`, where
`0 ≤ y i ≤ x` and `x ≤ δm² / δp · (log₂ (m / α) / (m - 1))²` for some `0 < α < m`. Then the
shifted matrix has nonnegative rank at least `α`. The slack matrix of a polytope in its dilate is
such a shift of the slack matrix of the polytope. -/
def FoolingSetRowShift : Prop :=
  ∀ {I : Type u} {J : Type v} {ι : Type w} [Fintype ι] [DecidableEq ι] (M : Matrix I J ℝ)
    (a : ι → I) (b : ι → J) (δm δp x α : ℝ) (y : I → ℝ), 2 ≤ Fintype.card ι → 0 < δm →
    δm ≤ 2 * δp → (∀ i, δm ≤ M (a i) (b i)) → (∀ i j, i ≠ j → M (a i) (b j) ≤ δp) →
    (∀ i j, i ≠ j → M (a i) (b j) = 0 ∨ M (a j) (b i) = 0) → (∀ i, 0 ≤ y i) → (∀ i, y i ≤ x) →
    0 < α → α < Fintype.card ι →
    x ≤ δm ^ 2 / δp * (Real.logb 2 (Fintype.card ι / α) / (Fintype.card ι - 1)) ^ 2 →
      ∀ k : ℕ, (k : ℝ) < α → (k : ℕ∞) < nonnegRank (fun i j => M i j + y i : Matrix I J ℝ)

/-- **Approximations of the unit cube.** For `n ≥ 1` and `1 ≤ ρ ≤ 1 + 1 / (4 (2n - 1)²)`, every
polyhedron between the cube `[0, 1]^n` and its dilate by `ρ` has extension complexity at least
`√2 · n`. -/
def XcUnitCubeDilate : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 1 ≤ n → 1 ≤ ρ → ρ - 1 ≤ 1 / (4 * (2 * (n : ℝ) - 1) ^ 2) →
    ∀ k : ℕ, (k : ℝ) < √2 * n → (k : ℕ∞) < xcPair (unitCube n) (ρ • unitCube n)

/-- **Approximations of the cube `[-1, 1]^n`.** For `n ≥ 1` and `1 ≤ ρ ≤ 1 + 1 / (2 (2n - 1)²)`,
every polyhedron between the cube `[-1, 1]^n` and its dilate by `ρ` has extension complexity at
least `√2 · n`. -/
def XcCubeDilate : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 1 ≤ n → 1 ≤ ρ → ρ - 1 ≤ 1 / (2 * (2 * (n : ℝ) - 1) ^ 2) →
    ∀ k : ℕ, (k : ℝ) < √2 * n → (k : ℕ∞) < xcPair (cube n) (ρ • cube n)

end Lemmata.CommonInfoUDISJ
