module

public import Lemmata.ThreeSpaceNine.FiniteCycleCenters
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring SimpleGraph

private theorem labeled_square_edges : ∀ i j : Fin 5, {i,j} ∈ cycleEdges false →
    ∃ a b : Fin 4, a.castSucc = i ∧ b.castSucc = j ∧ (cycleGraph 4).Adj a b := by decide +kernel

private theorem labeled_pentagon_edges : ∀ i j : Fin 5, {i,j} ∈ cycleEdges true →
    (cycleGraph 5).Adj i j := by decide +kernel

private theorem permuted_adjacency (C : SpherePalette 5) (p : UnitSphere) (e : Equiv.Perm (Fin 5))
    {i j : Fin 5} (h : (persistentGraph C p).Adj (e i) (e j)) :
    (persistentGraph (permuteSpherePalette C e) p).Adj i j :=
  ⟨fun he => h.1 (congrArg e he),h.2⟩

/-- A cyclic subgraph of a persistent graph contains all four or five
edges of a canonical cycle after a permutation of labels. -/
theorem subgraph_cycle_labels (C : SpherePalette 5) (p : UnitSphere) {G : SimpleGraph (Fin 5)}
    (hle : G ≤ persistentGraph C p) (h : ¬ G.IsAcyclic) :
    ∃ (e : Equiv.Perm (Fin 5)) (b : Bool), ∀ i j : Fin 5, {i,j} ∈ cycleEdges b → G.Adj (e i) (e j) := by
  classical
  rw [isAcyclic_iff_free_cycleGraph] at h
  simp only [Free,not_forall,Classical.not_not] at h
  obtain ⟨n,hn,⟨f⟩⟩ := h
  have hn' : n ≤ 5 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  interval_cases n
  · exact (persistentGraph_no_triangle C p (hle (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 0 1)))
      (hle (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 1 2))) (hle (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 2 0)))).elim
  · obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Fin.castSucc f (Fin.castSucc_injective 4) f.injective
    refine ⟨e,false,?_⟩
    intro i j hij
    obtain ⟨a,b,rfl,rfl,hab⟩ := labeled_square_edges i j hij
    rw [he,he]
    exact f.toHom.map_adj hab
  · let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
    exact ⟨e,true,fun i j hij => f.toHom.map_adj (labeled_pentagon_edges i j hij)⟩

/-- A cyclic persistent graph is a labeled square or pentagon. -/
theorem labeled_cycle_of_not_acyclic (C : SpherePalette 5) (p : UnitSphere)
    (h : ¬ (persistentGraph C p).IsAcyclic) :
    ∃ (e : Equiv.Perm (Fin 5)) (b : Bool), HasLabeledCycle (permuteSpherePalette C e) p b := by
  obtain ⟨e,b,he⟩ := subgraph_cycle_labels C p le_rfl h
  exact ⟨e,b,fun i j hij => permuted_adjacency C p e (he i j hij)⟩

/-- Outside a finite set of centers, the persistent graph is a forest. -/
theorem finite_nonforest_centers {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) :
    {p | ¬ (persistentGraph C p).IsAcyclic}.Finite :=
  (finite_cycle_centers no).subset (fun p hp => labeled_cycle_of_not_acyclic C p hp)

end Lemmata.ThreeSpaceNine
