module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Approximation limits of linear programs: definitions

The linear encoding of the maximum clique problem of Braun, Fiorini, Pokutta and Steurer, and the
neighbourhoods of a set of matrices in the entrywise `ℓ₁`-norm.

A set `X` of vertices is encoded by the matrix `b bᵀ` of its indicator vector, so the feasible
solutions are the vertices of the correlation polytope. A graph `G` on a subset `S` of the ground
set is encoded by the objective function `w^G`: its diagonal entries are `1` on `S`, its entries
at the pairs of distinct non-adjacent vertices of `S` are `-1`, and all other entries are `0`.
-/

namespace Lemmata.ApproxLimitsLP

variable {α : Type*}

open Classical in
/-- The value `⟨w^G, x⟩` at the matrix `x` of the objective function of the graph `G` on the
vertex set `S`: the sum of the diagonal entries of `x` over `S`, minus the sum of its entries
over the ordered pairs of distinct non-adjacent vertices of `S`. -/
noncomputable def cliqueValue (S : Finset α) (G : SimpleGraph α) (x : Matrix α α ℝ) : ℝ :=
  ∑ i ∈ S, x i i - ∑ i ∈ S, ∑ j ∈ S, if i ≠ j ∧ ¬G.Adj i j then x i j else 0

/-- The **clique number** of the graph `G` on the vertex set `S`: the largest number of elements
of a clique of `G` contained in `S`. -/
noncomputable def cliqueNumOn (S : Finset α) (G : SimpleGraph α) : ℕ :=
  sSup {k | ∃ X : Finset α, X ⊆ S ∧ G.IsClique (X : Set α) ∧ X.card = k}

/-- The **outer polyhedron of the encoding of the maximum clique problem**: the matrices `x` with
`⟨w^G, x⟩ ≤ ω(G)` for every graph `G` on a subset of the ground set, and with nonnegative entries
off the diagonal. -/
def cliqueOuter (α : Type*) : Set (Matrix α α ℝ) :=
  {x | (∀ (S : Finset α) (G : SimpleGraph α), cliqueValue S G x ≤ cliqueNumOn S G) ∧
    ∀ i j, i ≠ j → 0 ≤ x i j}

/-- The **unit box**: the matrices with all entries between `0` and `1`. -/
def unitBox (α : Type*) : Set (Matrix α α ℝ) :=
  {x | ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1}

/-- The closed **`ε`-neighbourhood** of the set `S` of matrices in the entrywise `ℓ₁`-norm. -/
def l1Neighbourhood [Fintype α] (S : Set (Matrix α α ℝ)) (ε : ℝ) : Set (Matrix α α ℝ) :=
  {x | ∃ x₀ ∈ S, ∑ i, ∑ j, |x i j - x₀ i j| ≤ ε}

end Lemmata.ApproxLimitsLP
