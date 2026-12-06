module

public import Lemmata.MinimumSOSBasis.LowerBound

@[expose] public section

open Finset

noncomputable section
namespace Lemmata.MinimumSOSBasis
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

/-- Reflexive adjacency is an equivalence relation precisely for unions of cliques. -/
def IsClusterGraph (H : SimpleGraph (Fin n)) : Prop :=
  Equivalence (fun i j => i = j ∨ H.Adj i j)

def deletedEdges (G H : SimpleGraph (Fin n)) : Finset (Pair n) :=
  univ.filter (fun p => G.Adj p.val.1 p.val.2 ∧ ¬ H.Adj p.val.1 p.val.2)

/-- Standard edge-deletion formulation: a cluster subgraph obtained by deleting ≤ k edges. -/
def EdgeClusterDeletion (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin n), H ≤ G ∧ IsClusterGraph H ∧ (deletedEdges G H).card ≤ k

def keptGraph (C : Setoid (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ C.r i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, C.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem keptGraph_isCluster (C : Setoid (Fin n)) : IsClusterGraph (keptGraph C) := by
  refine ⟨fun i => Or.inl rfl, ?_, ?_⟩
  · rintro i j (h | h)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.1.symm, C.symm h.2⟩
  · rintro i j k (rfl | hij) hjk
    · exact hjk
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    by_cases hik : i = k
    · exact Or.inl hik
    · exact Or.inr ⟨hik, C.trans hij.2 hjk.2⟩

/-- The partition and edge-deletion source problems agree, including their budgets. -/
theorem clusterDeletion_iff_edgeDeletion (G : SimpleGraph (Fin n)) (k : ℕ) :
    ClusterDeletion G k ↔ EdgeClusterDeletion G k := by
  constructor
  · rintro ⟨C, hC, hk⟩
    refine ⟨keptGraph C, ?_, keptGraph_isCluster C, ?_⟩
    · intro i j h; exact hC i j h.1 h.2
    · have he : deletedEdges G (keptGraph C) = crossing G C := by
        ext p; simp [deletedEdges, crossing, keptGraph, p.property.ne]
      simpa [he] using hk
  · rintro ⟨H, hHG, hH, hk⟩
    let C : Setoid (Fin n) := ⟨fun i j => i = j ∨ H.Adj i j, hH⟩
    refine ⟨C, ?_, ?_⟩
    · intro i j hij hc
      exact hHG (hc.resolve_left hij)
    · have he : crossing G C = deletedEdges G H := by
        ext p
        simp only [deletedEdges, crossing, mem_filter, mem_univ, true_and]
        change (G.Adj p.val.1 p.val.2 ∧ ¬(p.val.1 = p.val.2 ∨ H.Adj p.val.1 p.val.2)) ↔ _
        simp [p.property.ne]
      simpa [he] using hk

end Lemmata.MinimumSOSBasis
