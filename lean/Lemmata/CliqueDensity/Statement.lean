module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Lemmata.CliqueDensity

/-- The weighted `j`-clique count `C_j(x) = ∑_{Q ∈ S_j} ∏_{v ∈ Q} x_v` of a finite simple graph
`G` with vertex weights `x`. -/
def countCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (j : ℕ) : ℝ :=
  ∑ Q ∈ G.cliqueFinset j, ∏ v ∈ Q, x v

/-- **Reiher's clique density theorem.** For every nonempty finite simple graph `G`, there exist a
unique integer `k ≥ 1` and unique real numbers `a > 0` and `0 ≤ b < 1` satisfying
`k + b = |V(G)| / a` and `C(k, 2) + k * b = |E(G)| / a^2`. For these parameters and every integer
`r ≥ 3`, `G` contains at least `C(k, r) * a^r + C(k, r - 1) * a^r * b` cliques of size `r`. -/
def ReiherCliqueDensity : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    let P (k : ℕ) (a b : ℝ) : Prop :=
      1 ≤ k ∧ 0 < a ∧ 0 ≤ b ∧ b < 1 ∧
      (k : ℝ) + b = (Fintype.card V : ℝ) / a ∧
      (k.choose 2 : ℝ) + k * b = (G.edgeFinset.card : ℝ) / a ^ 2
    (∃! p : ℕ × ℝ × ℝ, P p.1 p.2.1 p.2.2) ∧
    ∀ k : ℕ, ∀ a b : ℝ, P k a b →
      ∀ r : ℕ, 3 ≤ r →
        (k.choose r : ℝ) * a ^ r + (k.choose (r - 1) : ℝ) * a ^ r * b
          ≤ ((G.cliqueFinset r).card : ℝ)

/-- **Vertex-weighted clique density bound.** For integers `k ≥ 1` and `r ≥ 3` and nonnegative
vertex weights summing to `k + b` with `0 ≤ b ≤ 1`, if `C_2(x) = C(k, 2) + k * b`, then
`C_r(x) ≥ C(k, r) + C(k, r - 1) * b`. -/
def WeightedCliqueDensity : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ), (∀ v, 0 ≤ x v) →
    ∀ (k r : ℕ), 1 ≤ k → 3 ≤ r →
    ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
      (∑ v, x v) = k + b →
      countCliques G x 2 = k.choose 2 + k * b →
      (k.choose r : ℝ) + k.choose (r - 1) * b ≤ countCliques G x r

/-- **Uniform-clique support principle.** Let `U ⊆ (V → ℝ)` be open, `f` a concave function of the
weighted clique counts `j ↦ C_j(x)`, and `g` an affine function of them. If `x` minimizes
`f (countCliques G ·)` over `{y ∈ U | (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0}` and maximizes
`∑ v, (y v)^2` among all such minimizers, then the positive-weight vertices of `x` form a uniformly
weighted clique. -/
def SupportUniformClique : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Set (V → ℝ)), IsOpen U →
    ∀ (f : (ℕ → ℝ) → ℝ), ConcaveOn ℝ Set.univ f →
    ∀ (g : (ℕ → ℝ) →ᵃ[ℝ] ℝ) (x : V → ℝ),
      let D : Set (V → ℝ) := {y | y ∈ U ∧ (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0}
      x ∈ D →
      (∀ y ∈ D, f (countCliques G x) ≤ f (countCliques G y)) →
      (∀ y ∈ D, f (countCliques G y) = f (countCliques G x) →
        ∑ v, (y v) ^ 2 ≤ ∑ v, (x v) ^ 2) →
      G.IsClique {v | 0 < x v} ∧ ∀ u w, 0 < x u → 0 < x w → x u = x w

/-- **Classical convex clique density bound.** For any finite simple graph `G`, nonnegative vertex
weights summing to `N > 0`, and integer `r ≥ 3`,
`C_r(x) ≥ (N^r / r!) ∏_{i=1}^{r-1} max(1 - i (1 - 2 C_2(x) / N^2), 0)`. -/
def ConvexCliqueBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ), (∀ v, 0 ≤ x v) →
    ∀ N : ℝ, 0 < N → (∑ v, x v) = N →
    ∀ r : ℕ, 3 ≤ r →
      (N ^ r / (Nat.factorial r : ℝ)) *
        ∏ i ∈ Finset.Ico 1 r, max (1 - (i : ℝ) * (1 - 2 * countCliques G x 2 / N ^ 2)) 0
        ≤ countCliques G x r

end Lemmata.CliqueDensity
