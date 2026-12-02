module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

end Lemmata.AverageCaseSTAB
