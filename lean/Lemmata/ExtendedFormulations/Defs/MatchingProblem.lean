module

public import Lemmata.ExtendedFormulations.Defs.Matching
public import Lemmata.ExtendedFormulations.Defs.Problem

@[expose] public section

/-!
# The matching problem on odd sets

The approximation problem `Matching*_ε`: the feasible solutions are the perfect matchings of a
complete graph, and there is an objective function for every set `U` of vertices of odd size,
the number of edges of the matching inside `U`. Its slack matrix is the matrix `S^{+ε}` with the
entries `(|δ(U) ∩ M| - 1 + ε) / 2`.
-/

namespace Lemmata.ExtendedFormulations

/-- The **slack matrix** `S^{+ε}` of the matching problem. Its rows are the perfect matchings
`μ`, its columns the sets `U` of odd size, and its entries are `(|δ(U) ∩ M| - 1 + ε) / 2`. -/
noncomputable def matchingSlack (V : Type*) [DecidableEq V] (ε : ℝ) :
    Matrix {μ : V → V // IsPerfectMatching μ} {U : Finset V // Odd U.card} ℝ :=
  fun μ U => ((crossing μ.1 U.1 : ℝ) - 1 + ε) / 2

/-- The **formulation complexity** of the approximation problem `Matching*_ε`: the feasible
solutions are the perfect matchings, the objective functions are those of the complete graphs on
the sets `U` of odd size, with the value `|E[U] ∩ M|`, and the approximation guarantee is
`(|U| - 1 + ε) / 2`. -/
noncomputable def fcMatchingOddSets (V : Type*) [DecidableEq V] (ε : ℝ) : ℕ∞ :=
  fcLP 1
    (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges μ.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2)

end Lemmata.ExtendedFormulations
