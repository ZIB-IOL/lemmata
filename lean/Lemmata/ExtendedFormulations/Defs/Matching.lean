module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Perfect matchings

A perfect matching of the complete graph on `V` is given by the map that sends every vertex to
its partner: an involution of `V` without fixed points. For a set `U` of vertices, the edges of
the matching either cross `U`, lie inside `U`, or avoid `U`.
-/

namespace Lemmata.ExtendedFormulations

variable {V : Type*}

/-- A **perfect matching** of the complete graph on `V`, given by the map that sends every vertex
to its partner: an involution without fixed points. The edges of the matching are the pairs
`{v, μ v}`. -/
def IsPerfectMatching (μ : V → V) : Prop :=
  (∀ v, μ (μ v) = v) ∧ ∀ v, μ v ≠ v

instance [Fintype V] [DecidableEq V] : DecidablePred (IsPerfectMatching (V := V)) := fun μ => by
  unfold IsPerfectMatching
  infer_instance

/-- The perfect matchings of the complete graph on a finite set form a finite set. -/
instance instFintypePerfectMatching [Fintype V] [DecidableEq V] :
    Fintype {μ : V → V // IsPerfectMatching μ} :=
  Subtype.fintype _

/-- The sets of odd size of a finite set form a finite set. -/
instance instFintypeOddSet [Fintype V] [DecidableEq V] : Fintype {U : Finset V // Odd U.card} :=
  Subtype.fintype _

/-- A **perfect matching of the complete graph on a set** `S` of vertices, as a map on all
vertices: an involution that maps `S` to itself without fixed points and fixes the vertices
outside `S`. All subsets of the vertices are treated in one type, which is convenient for
arguments that remove vertices. -/
def IsPerfectMatchingOn (S : Finset V) (μ : V → V) : Prop :=
  (∀ v, μ (μ v) = v) ∧ (∀ v ∈ S, μ v ∈ S ∧ μ v ≠ v) ∧ ∀ v, v ∉ S → μ v = v

/-- The number `|δ(U) ∩ M|` of **crossing edges**: the edges of the matching `μ` with exactly one
endpoint in `U`, counted by their endpoints in `U`. -/
def crossing [DecidableEq V] (μ : V → V) (U : Finset V) : ℕ :=
  (U.filter fun v => μ v ∉ U).card

/-- The number `|E[U] ∩ M|` of edges of the matching `μ` with both endpoints in `U`: the value of
the objective function of the complete graph on `U`. -/
noncomputable def insideEdges [DecidableEq V] (μ : V → V) (U : Finset V) : ℝ :=
  ((U.filter fun v => μ v ∈ U).card : ℝ) / 2

end Lemmata.ExtendedFormulations
