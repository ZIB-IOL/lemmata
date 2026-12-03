module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Average case polyhedral complexity of the stable set problem: definitions

The gadget graph: the subdivision of the complete graph on `t` vertices in which every edge is
replaced by a path with `2 ℓ + 3` edges.
-/

namespace Lemmata.AverageCaseSTAB

/-- The ordered pairs of different vertices of the complete graph on `t` vertices. -/
abbrev OrdPair (t : ℕ) : Type :=
  {p : Fin t × Fin t // p.1 ≠ p.2}

/-- The vertices of the gadget: the `t` vertices of the complete graph, and for every ordered
pair `(i, j)` the `ℓ + 1` inner vertices of the path from `i` to `j` that are closer to `i`. The
vertex `((i, j), s)` has distance `s + 1` from `i`, and the two vertices `((i, j), ℓ)` and
`((j, i), ℓ)` are the middle vertices of the path. -/
abbrev GadgetVertex (t ℓ : ℕ) : Type :=
  Fin t ⊕ (OrdPair t × Fin (ℓ + 1))

/-- The steps along the paths of the gadget, in one direction: from `i` to the first vertex of
the half path of `(i, j)`, from a vertex of a half path to the next one, and between the two
middle vertices of a path. -/
def gadgetStep (t ℓ : ℕ) : GadgetVertex t ℓ → GadgetVertex t ℓ → Prop
  | .inl i, .inr (p, s) => p.1.1 = i ∧ (s : ℕ) = 0
  | .inr (p, s), .inr (q, r) =>
      (p = q ∧ (s : ℕ) + 1 = r) ∨
        (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 ∧ (s : ℕ) = ℓ ∧ (r : ℕ) = ℓ)
  | _, _ => False

/-- The **gadget graph**: the subdivision of the complete graph on `t` vertices in which every
edge is replaced by a path with `2 ℓ + 3` edges. -/
def gadget (t ℓ : ℕ) : SimpleGraph (GadgetVertex t ℓ) :=
  SimpleGraph.fromRel (gadgetStep t ℓ)

/-- Every induced subgraph of `H` has **average degree at most `d`**: for every finite set `S`
of vertices, twice the number of edges of `H` inside `S` is at most `d |S|`. -/
def AvgDegreeLE {W : Type*} (H : SimpleGraph W) (d : ℝ) : Prop :=
  ∀ S : Finset W, 2 * ((H.induce (S : Set W)).edgeSet.ncard : ℝ) ≤ d * S.card

/-- The quantity `g` of the second moment lemma, for a graph with `v` vertices all of whose
induced subgraphs have average degree at most `d`: `v² p ^ (-d/2) (1 - p) ^ (-v/2) / m`. -/
noncomputable def existenceRatio (m v : ℕ) (d p : ℝ) : ℝ :=
  (v : ℝ) ^ 2 * p ^ (-(d / 2)) * (1 - p) ^ (-((v : ℝ) / 2)) / m

/-! ### The uniform model -/

open Lemmata.ExtendedFormulations

/-- **Graphs with vertices in `V`**: a set `a` of elements of `V` and a graph with vertex set
`a`. -/
abbrev VertexGraph (V : Type*) : Type _ :=
  Σ a : Finset V, SimpleGraph a

/-- **The objective functions of the uniform model** for a family `𝒢` of graphs with vertices in
`V`. Every graph `G` of the family has an objective function `f G` on the subsets of `V`, whose
maximum is the stability number of `G`, and with `f G S = |V(G) ∩ S|` whenever `V(G) ∩ S` has at
most one element. -/
def IsUniformObjective {V : Type*} [DecidableEq V] (𝒢 : Set (VertexGraph V))
    (f : VertexGraph V → Finset V → ℝ) : Prop :=
  ∀ G ∈ 𝒢, (∀ S, f G S ≤ (G.2.indepNum : ℝ)) ∧ (∃ S, f G S = (G.2.indepNum : ℝ)) ∧
    ∀ S, (G.1 ∩ S).card ≤ 1 → f G S = ((G.1 ∩ S).card : ℝ)

/-- **The formulation complexity of a problem of the uniform model** with relative error `ρ`:
the feasible solutions are all subsets of `V`, the instances are the graphs of the family, with
the objective functions `f`, and the value of the linear program for a graph `G` is at most
`(1 + ρ) α(G)`. -/
noncomputable def fcUniform {V : Type*} (𝒢 : Set (VertexGraph V))
    (f : VertexGraph V → Finset V → ℝ) (ρ : ℝ) : ℕ∞ :=
  fcLP 1 (fun (G : 𝒢) (S : Finset V) => f G.1 S)
    (fun G => (1 + ρ) * (G.1.2.indepNum : ℝ)) (fun G => (G.1.2.indepNum : ℝ))

/-- **The edge deletion objective.** The number of vertices of `G` in `S` minus the number of
edges of `G` with both ends in `S`: the size of the stable set that is left when one end of every
such edge is deleted is at least this number. -/
noncomputable def edgeDeletionObjective {V : Type*} [DecidableEq V] (G : VertexGraph V)
    (S : Finset V) : ℝ :=
  ((G.1 ∩ S).card : ℝ) -
    (({e ∈ G.2.edgeSet | ∀ x ∈ e, (x : V) ∈ S} : Set (Sym2 G.1)).ncard : ℝ)

end Lemmata.AverageCaseSTAB
