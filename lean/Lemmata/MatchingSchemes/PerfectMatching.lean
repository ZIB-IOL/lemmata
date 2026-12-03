module

public import Lemmata.MatchingSchemes.Defs

@[expose] public section

/-!
# Perfect matchings, under the names of this entry

Perfect matchings of a complete graph, the number of edges of a matching that cross a set, the
number of its edges inside a set, the slack matrix `S^{+ε}` and the problem `Matching*_ε` are
defined in the entry `extended-formulations-core`, where other entries use them too. Here they
get the names under which this entry states its results.
-/

namespace Lemmata.MatchingSchemes

variable {V : Type*}

/-- A **perfect matching** of the complete graph on `V`, given by the map that sends every vertex
to its partner: an involution without fixed points. The edges of the matching are the pairs
`{v, μ v}`. It is defined in the entry `extended-formulations-core`. -/
abbrev IsPerfectMatching (μ : V → V) : Prop :=
  ExtendedFormulations.IsPerfectMatching μ

/-- The number `|δ(U) ∩ M|` of **crossing edges**: the edges of the matching `μ` with exactly one
endpoint in `U`, counted by their endpoints in `U`. It is defined in the entry
`extended-formulations-core`. -/
abbrev crossing [DecidableEq V] (μ : V → V) (U : Finset V) : ℕ :=
  ExtendedFormulations.crossing μ U

/-- The number `|E[U] ∩ M|` of edges of the matching `μ` with both endpoints in `U`: the value of
the objective function of the complete graph on `U`. It is defined in the entry
`extended-formulations-core`. -/
noncomputable abbrev insideEdges [DecidableEq V] (μ : V → V) (U : Finset V) : ℝ :=
  ExtendedFormulations.insideEdges μ U

/-- The **slack matrix** `S^{+ε}` of the matching problem. Its rows are the perfect matchings
`μ`, its columns the sets `U` of odd size, and its entries are `(|δ(U) ∩ M| - 1 + ε) / 2`. It is
defined in the entry `extended-formulations-core`. -/
noncomputable abbrev matchingSlack (V : Type*) [DecidableEq V] (ε : ℝ) :
    Matrix {μ : V → V // IsPerfectMatching μ} {U : Finset V // Odd U.card} ℝ :=
  ExtendedFormulations.matchingSlack V ε

/-- The **formulation complexity** of the approximation problem `Matching*_ε`: the feasible
solutions are the perfect matchings, the objective functions are those of the complete graphs on
the sets `U` of odd size, with the value `|E[U] ∩ M|`, and the approximation guarantee is
`(|U| - 1 + ε) / 2`. It is defined in the entry `extended-formulations-core`. -/
noncomputable abbrev fcMatchingOddSets (V : Type*) [DecidableEq V] (ε : ℝ) : ℕ∞ :=
  ExtendedFormulations.fcMatchingOddSets V ε

end Lemmata.MatchingSchemes
