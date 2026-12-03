module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Common information and unique disjointness: definitions

The squared Hellinger distance of two distributions on a finite type, and the condition under
which the common information of matrices with the pattern of unique disjointness is bounded: a
fair coin for every element of the ground set, and the event that no element lies in the row set
when its coin shows heads and none lies in the column set when its coin shows tails.
-/

namespace Lemmata.CommonInfoUDISJ

/-- The **squared Hellinger distance** `1 - ∑ √(μ k * ν k)` of two distributions `μ` and `ν` on a
finite type. -/
noncomputable def hellingerSq {K : Type*} [Fintype K] (μ ν : K → ℝ) : ℝ :=
  1 - ∑ k, √(μ k * ν k)

/-- The **condition of unique disjointness**. Its values are the sets `c` of the elements whose
coin shows heads. Given the row set `a` and the column set `b`, the weight of `c` is one if no
element of `a` shows heads and no element of `b` shows tails, and zero otherwise. -/
def udisjCondition (α : Type*) [DecidableEq α] : Finset α → Matrix (Finset α) (Finset α) ℝ :=
  fun c a b => if Disjoint a c ∧ b ⊆ c then 1 else 0

/-- The **condition that the row set and the column set are disjoint**: an event, with one
value, whose weight is one at the disjoint pairs and zero at the others. -/
def disjointCondition (α : Type*) [DecidableEq α] : Unit → Matrix (Finset α) (Finset α) ℝ :=
  fun _ a b => if Disjoint a b then 1 else 0

/-- The **mass** of a family `𝒜` of row sets and a family `ℬ` of column sets under the
condition of unique disjointness: the probability that the row set lies in `𝒜` and the column
set in `ℬ` when the row set `a`, the column set `b` and the coins `c` are uniform on the `4^n`
triples with `a` disjoint from `c` and `b ⊆ c`. A disjoint pair `(a, b)` has the probability
`2^(-(n + |a| + |b|))`, and the other pairs have probability zero. -/
noncomputable def udisjMass {α : Type*} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) :
    ℝ :=
  ∑ a ∈ 𝒜, ∑ b ∈ ℬ,
    if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0

/-- The **correlation polytope of a family** `ℬ` of sets: the convex hull of the vertices
`b bᵀ` of the correlation polytope for the sets `b` of the family. -/
def corPolytopeOn {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α)) : Set (Matrix α α ℝ) :=
  convexHull ℝ (Lemmata.ExtendedFormulations.corPoint '' (ℬ : Set (Finset α)))

/-- The **relaxation of the correlation polytope by a family** `𝒜` of sets: the matrices that
satisfy the inequalities `⟨2 diag(a) - a aᵀ, x⟩ ≤ 1` of the sets `a` of the family. -/
def corRelaxationOn {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) : Set (Matrix α α ℝ) :=
  {x | ∀ a ∈ 𝒜, 2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j ≤ 1}

/-- The **cube** `[-1, 1]^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i| ≤ 1}

/-- The **unit cube** `[0, 1]^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

end Lemmata.CommonInfoUDISJ
