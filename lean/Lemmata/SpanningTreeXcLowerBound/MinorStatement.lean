module

public import Lemmata.SpanningTreeXcLowerBound.Statement

@[expose] public section

/-!
# Spanning tree polytopes of graph minors

The complete-graph lower bound extends to graphs with a large clique minor. Here a minor
model is a partition of the vertices of the larger graph into connected branch sets. Any
minor model of a nonempty connected minor in a finite connected graph can be extended to
such a spanning model by assigning the remaining vertices to adjacent branch sets.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations

/-- The spanning tree polytope of a graph, in the same edge space as the core entry. -/
def graphTreePolytope {V : Type*} (G : SimpleGraph V) : Set (Sym2 V → ℝ) :=
  convexHull ℝ (graphIncidence '' {T : SimpleGraph V | T ≤ G ∧ T.IsTree})

/-- A graph minor model whose branch sets partition the vertices. Each fiber is connected
(and in particular nonempty), and every edge of `H` has a representative in `G`. -/
structure SpanningMinorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  vertexMap : V → W
  fiber_connected : ∀ w, (G.induce {v | vertexMap v = w}).Connected
  edge_exists : ∀ ⦃w z⦄, H.Adj w z →
    ∃ u v, vertexMap u = w ∧ vertexMap v = z ∧ G.Adj u v

/-- The usual disjoint connected branch-set model of a minor: the union of the branch sets
need not span the larger graph. -/
def HasMinor {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ s : Set V, Nonempty (SpanningMinorModel (G.induce s) H)

/-- **Minor transfer.** The spanning tree polytope of a connected graph minor is affinely
isomorphic to a face of the spanning tree polytope of the larger graph. -/
def GraphMinorFace : Prop :=
  ∀ {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W},
    G.Connected → H.Connected → HasMinor G H →
    ∃ (g : (Sym2 V → ℝ) →ᵃ[ℝ] ℝ) (π : (Sym2 V → ℝ) →ᵃ[ℝ] (Sym2 W → ℝ)),
      (∀ x ∈ graphTreePolytope G, 0 ≤ g x) ∧
      π '' (graphTreePolytope G ∩ {x | g x = 0}) = graphTreePolytope H ∧
      Set.InjOn π (graphTreePolytope G ∩ {x | g x = 0})

/-- **Minor monotonicity.** Taking a connected minor of a connected graph does not increase
spanning tree extension complexity. -/
def GraphMinorXc : Prop :=
  ∀ {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W},
    G.Connected → H.Connected → HasMinor G H → xc (graphTreePolytope H) ≤ xc (graphTreePolytope G)

/-- **Clique-minor lower bound.** The explicit bound for the complete graph on `t` vertices
also holds in every connected graph with this clique as a minor. -/
def CliqueMinorXcLowerBound : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}, 2 ^ 20 ≤ t →
    G.Connected → HasMinor G (⊤ : SimpleGraph (Fin t)) →
    (explicitBound t : ℕ∞) ≤ xc (graphTreePolytope G)

end Lemmata.SpanningTreeXcLowerBound
