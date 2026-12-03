module

public import Lemmata.AverageCaseSTAB.Defs

@[expose] public section

/-!
# The edge deletion objective

The objective function `f_G(S) = |V(G) ∩ S| - |E(G[S])|` of the paper satisfies the two
conditions of the uniform model: a set `T` of vertices has at most `α(G)` vertices more than
edges inside it, since deleting one end of an edge inside `T` removes one vertex and at least
one edge.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

/-- A set of vertices has at most `α(G)` vertices more than edges inside it. -/
theorem card_le_indepNum_add_edges {α : Type*} [Finite α] [DecidableEq α] (G : SimpleGraph α)
    (T : Finset α) :
    T.card ≤ G.indepNum + ({e ∈ G.edgeSet | ∀ x ∈ e, x ∈ T} : Set (Sym2 α)).ncard := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hT : G.IsIndepSet (T : Set α)
    · exact (hn ▸ hT.card_le_indepNum).trans (Nat.le_add_right _ _)
    · rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hT
      simp only [not_forall, Finset.mem_coe, not_not] at hT
      obtain ⟨x, hx, y, hy, -, hadj⟩ := hT
      have h1 := ih (T.erase x).card (by
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega) (T.erase x) rfl
      have hss : ({e ∈ G.edgeSet | ∀ v ∈ e, v ∈ T.erase x} : Set (Sym2 α)) ⊂
          {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ T} := by
        refine ⟨fun e he => ⟨he.1, fun v hv => Finset.mem_of_mem_erase (he.2 v hv)⟩,
          fun hsub => ?_⟩
        have hmem : s(x, y) ∈ ({e ∈ G.edgeSet | ∀ v ∈ e, v ∈ T} : Set (Sym2 α)) :=
          ⟨hadj, fun v hv => by
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact hx
            · exact hy⟩
        exact Finset.notMem_erase x T ((hsub hmem).2 x (Sym2.mem_mk_left x y))
      have h2 := Set.ncard_lt_ncard hss (Set.toFinite _)
      rw [Finset.card_erase_of_mem hx] at h1
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega

variable {V : Type*} [DecidableEq V]

/-- The vertices of a graph that lie in a set, as a set of vertices of the graph. -/
theorem card_filter_mem_eq (a S : Finset V) :
    (univ.filter fun x : a => (x : V) ∈ S).card = (a ∩ S).card := by
  refine Finset.card_bij (fun x _ => (x : V)) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    (fun v hv => ?_)
  · exact Finset.mem_inter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
  · obtain ⟨hva, hvS⟩ := Finset.mem_inter.mp hv
    exact ⟨⟨v, hva⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, rfl⟩

namespace Proof

/-- **The edge deletion objective is an objective of the uniform model**, for every family. -/
theorem isUniformObjective_edgeDeletion (𝒢 : Set (VertexGraph V)) :
    IsUniformObjective 𝒢 edgeDeletionObjective := by
  intro G _
  have hedge : ∀ S : Finset V, ({e ∈ G.2.edgeSet | ∀ x ∈ e, (x : V) ∈ S} : Set (Sym2 G.1)) =
      {e ∈ G.2.edgeSet | ∀ x ∈ e, x ∈ univ.filter fun x : G.1 => (x : V) ∈ S} := by
    intro S
    ext e
    simp
  refine ⟨fun S => ?_, ?_, fun S hS => ?_⟩
  · have h := card_le_indepNum_add_edges G.2 (univ.filter fun x : G.1 => (x : V) ∈ S)
    rw [card_filter_mem_eq, ← hedge] at h
    have h' : ((G.1 ∩ S).card : ℝ) ≤ (G.2.indepNum : ℝ) +
        (({e ∈ G.2.edgeSet | ∀ x ∈ e, (x : V) ∈ S} : Set (Sym2 G.1)).ncard : ℝ) := by
      exact_mod_cast h
    unfold edgeDeletionObjective
    linarith
  · obtain ⟨t, ht⟩ := G.2.exists_isNIndepSet_indepNum
    refine ⟨t.map (Function.Embedding.subtype _), ?_⟩
    have hcard : (G.1 ∩ t.map (Function.Embedding.subtype _)).card = G.2.indepNum := by
      rw [← card_filter_mem_eq, ← ht.card_eq]
      congr 1
      ext x
      simp
    have hnone : ({e ∈ G.2.edgeSet | ∀ x ∈ e, (x : V) ∈ t.map (Function.Embedding.subtype _)} :
        Set (Sym2 G.1)) = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro he hall
      induction e using Sym2.ind with
      | _ x y =>
        have hx : x ∈ t := by simpa using hall x (Sym2.mem_mk_left x y)
        have hy : y ∈ t := by simpa using hall y (Sym2.mem_mk_right x y)
        have hadj : G.2.Adj x y := he
        exact ht.isIndepSet (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
          (G.2.ne_of_adj hadj) hadj
    unfold edgeDeletionObjective
    rw [hcard, hnone, Set.ncard_empty]
    simp
  · have hnone : ({e ∈ G.2.edgeSet | ∀ x ∈ e, (x : V) ∈ S} : Set (Sym2 G.1)) = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro he hall
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G.2.Adj x y := he
        have hx : (x : V) ∈ G.1 ∩ S := Finset.mem_inter.mpr ⟨x.2, hall x (Sym2.mem_mk_left x y)⟩
        have hy : (y : V) ∈ G.1 ∩ S := Finset.mem_inter.mpr ⟨y.2, hall y (Sym2.mem_mk_right x y)⟩
        have hxy : (x : V) = y := Finset.card_le_one.mp hS _ hx _ hy
        exact G.2.ne_of_adj hadj (Subtype.ext hxy)
    unfold edgeDeletionObjective
    rw [hnone, Set.ncard_empty]
    simp

end Proof

end Lemmata.AverageCaseSTAB
