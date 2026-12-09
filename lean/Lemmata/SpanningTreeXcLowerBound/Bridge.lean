module

public import Lemmata.SpanningTreeXcLowerBound.Statement
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
-- The published API of `spanning-tree-min-split` hides the bodies of `subtourSlack` and
-- `edgeValue`; as in `SpanningTreeSymmetricEF.GraphBridge`, this supplemental import permits
-- kernel-checked unfolding. The public dependency remains the published modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

/-!
# From the full slack matrix to the extension complexity

The full spanning tree slack matrix of the entry `spanning-tree-min-split` is the slack matrix, in
the sense of the core entry `extended-formulations-core`, of the subtour and nonnegativity
inequalities at the incidence vectors of the spanning trees. The lower bound of the core through
slack matrices (`slack_lower_bound`) therefore bounds the extension complexity of the spanning
tree polytope from below by the nonnegative rank of `fullSlack n`. No complete description of the
polytope is needed: the inequalities only have to be valid.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The affine function `x ↦ |S| - 1 - x(E(S))` of a subtour inequality on the edge space. -/
def subtourFunctional (S : Finset (Fin n)) : (Sym2 (Fin n) → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (S.card : ℝ) - 1 - ∑ e ∈ S.sym2, x e
  linear := -∑ e ∈ S.sym2, LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 (Fin n) => ℝ) e
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, Finset.sum_add_distrib, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.coe_proj, Function.eval]
    ring

/-- The affine function `x ↦ x_e` of a nonnegativity inequality on the edge space. -/
def edgeFunctional (e : Edge n) : (Sym2 (Fin n) → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 (Fin n) => ℝ) s(e.val.1, e.val.2)).toAffineMap

/-- The affine function of a row of the full slack matrix. -/
def rowFunctional : Row n → (Sym2 (Fin n) → ℝ) →ᵃ[ℝ] ℝ
  | .inl S => subtourFunctional S.val
  | .inr e => edgeFunctional e

/-- The incidence vector of a spanning tree in the edge space of the core entry. -/
def treeVector (T : Tree n) : Sym2 (Fin n) → ℝ := graphIncidence T.val

/-- `fullSlack n` is the slack matrix of the row functionals at the tree incidence vectors. -/
theorem slackMatrix_eq_fullSlack :
    slackMatrix (rowFunctional (n := n)) treeVector = (fullSlack n : Matrix (Row n) (Tree n) ℝ) := by
  ext R T
  cases R with
  | inl S =>
    simp [slackMatrix, rowFunctional, subtourFunctional, treeVector, fullSlack, subtourSlack,
      edgeValue]
  | inr e =>
    simp only [slackMatrix, rowFunctional, edgeFunctional, treeVector, fullSlack, graphIncidence,
      LinearMap.coe_toAffineMap, LinearMap.coe_proj, Function.eval, SimpleGraph.mem_edgeSet]
    rfl

/-- The tree incidence vectors span the spanning tree polytope of the core entry. -/
theorem convexHull_treeVector :
    convexHull ℝ (Set.range (treeVector (n := n))) = spanningTreePolytope (Fin n) := by
  unfold spanningTreePolytope
  congr 1
  ext x
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.val, T.property, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨⟨T, hT⟩, rfl⟩

/-- For `n ≥ 3` the path `0 - 1 - 2 - ⋯` and its relabeling by the transposition of `0` and `1`
are spanning trees with different incidence vectors (they differ at the pair `{0, 2}`). -/
theorem exists_two_trees (hn : 3 ≤ n) : ∃ T₁ T₂ : Tree n, treeVector T₁ ≠ treeVector T₂ := by
  have hn0 : n ≠ 0 := by omega
  have hpath : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr hn0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let σ : Fin n ≃ Fin n := Equiv.swap i0 i1
  have hswap : ((SimpleGraph.pathGraph n).comap σ).IsTree :=
    (SimpleGraph.Iso.comap σ (SimpleGraph.pathGraph n)).isTree_iff.mpr hpath
  refine ⟨⟨_, hpath⟩, ⟨_, hswap⟩, fun h => ?_⟩
  have h02 := congrFun h s(i0, i2)
  have hσ0 : σ i0 = i1 := Equiv.swap_apply_left i0 i1
  have hσ2 : σ i2 = i2 := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [i0, i1, i2, Fin.ext_iff]
  have hno : ¬ (SimpleGraph.pathGraph n).Adj i0 i2 := by
    simp [SimpleGraph.pathGraph_adj, i0, i2]
  have hyes : ((SimpleGraph.pathGraph n).comap σ).Adj i0 i2 := by
    simp only [SimpleGraph.comap_adj, hσ0, hσ2, SimpleGraph.pathGraph_adj, i1, i2]
    simp
  simp only [treeVector, graphIncidence, SimpleGraph.mem_edgeSet] at h02
  simp [hno] at h02
  exact h02 hyes

/-- **Rank and extension complexity.** The nonnegative rank of the full slack matrix bounds the
extension complexity of the spanning tree polytope from below. -/
theorem rank_le_xc : RankLeXc := by
  intro n hn
  have hh : ∀ (R : Row n) (T : Tree n), 0 ≤ rowFunctional R (treeVector T) := by
    intro R T
    have h := fullSlack_nonnegative n hn R T
    rw [← congrFun (congrFun (slackMatrix_eq_fullSlack (n := n)) R) T] at h
    exact h
  obtain ⟨T₁, T₂, hne⟩ := exists_two_trees hn
  have key := slack_lower_bound rowFunctional treeVector hh ⟨T₁, T₂, hne⟩
  rw [slackMatrix_eq_fullSlack, convexHull_treeVector] at key
  exact key

end

end Lemmata.SpanningTreeXcLowerBound
