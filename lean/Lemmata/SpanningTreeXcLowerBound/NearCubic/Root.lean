module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Factor
public import Lemmata.SpanningTreeMinSplit.Trees
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Build an actual simple spanning tree from a parent map that
strictly decreases a level off the root. Count the internal edges
using the public definition on unordered pairs.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}

structure Rooted (n : ℕ) where
  root : Fin n
  par : Fin n → Fin n
  ht : Fin n → ℕ
  down : ∀ z, z ≠ root → ht (par z) < ht z

namespace Rooted
variable (t : Rooted n)

lemma par_ne (z : Fin n) (hz : z ≠ t.root) : z ≠ t.par z :=
  fun he => ne_of_lt (t.down z hz) (congrArg _ he.symm)

def links : Finset (Sym2 (Fin n)) := (univ.erase t.root).image fun z => s(z,t.par z)
def graph : SimpleGraph (Fin n) := fromEdgeSet (↑t.links : Set _)

lemma edge_set : t.graph.edgeSet = (↑t.links : Set _) := by
  rw [graph,edgeSet_fromEdgeSet]
  ext e
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact fun hd => t.par_ne z (mem_erase.mp hz).1 (Sym2.mk_isDiag_iff.mp hd)

lemma adj (z : Fin n) (hz : z ≠ t.root) : t.graph.Adj z (t.par z) := by
  rw [graph,fromEdgeSet_adj]
  exact ⟨mem_image.mpr ⟨z,mem_erase.mpr ⟨hz,mem_univ _⟩,rfl⟩,t.par_ne z hz⟩

lemma reach (z : Fin n) : t.graph.Reachable t.root z := by
  by_cases hz : z = t.root
  · rw [hz]
  · exact (reach (t.par z)).trans (t.adj z hz).symm.reachable
termination_by t.ht z
decreasing_by exact t.down z hz

theorem is_tree : t.graph.IsTree := by
  have hc : t.graph.Connected := (connected_iff_exists_forall_reachable _).mpr ⟨t.root,t.reach⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [edge_set,Finset.coe_sort_coe,Nat.card_eq_finsetCard]
  have hle : t.links.card ≤ (univ.erase t.root).card := card_image_le
  have hc' := card_erase_add_one (mem_univ t.root)
  simpa using (show t.links.card + 1 ≤ (univ : Finset (Fin n)).card by omega)

def tree : Tree n := ⟨t.graph,t.is_tree⟩

theorem internal (S : Finset (Fin n)) :
    (∑ e ∈ S.sym2, edgeValue t.tree e) =
      ∑ z ∈ univ.erase t.root, test (z ∈ S ∧ t.par z ∈ S) := by
  simp only [edgeValue,Lemmata.ExtendedFormulations.graphIncidence,tree,edge_set]
  rw [sum_boole,test_count]
  congr 1
  symm
  apply card_bij (fun z _ => s(z,t.par z))
  · intro z hz
    obtain ⟨hz,hm⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr hm,mem_image.mpr ⟨z,hz,rfl⟩⟩
  · intro z hz y hy he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · have hz' := t.down z (mem_erase.mp (mem_filter.mp hz).1).1
      have hy' := t.down y (mem_erase.mp (mem_filter.mp hy).1).1
      rw [h.2, h.1] at hz'
      exact (not_lt.mpr hy'.le hz').elim
  · intro e he
    obtain ⟨hm,he⟩ := mem_filter.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact ⟨z,mem_filter.mpr ⟨hz,mk_mem_sym2_iff.mp hm⟩,rfl⟩

lemma size_test (S : Finset (Fin n)) : (S.card:ℝ) = ∑ z, test (z ∈ S) := by
  rw [test_count,filter_mem_eq_inter,univ_inter]

lemma tight {S : Finset (Fin n)} (hr : t.root ∈ S) (hp : ∀ z ∈ S, t.par z ∈ S) :
    subtourSlack t.tree S = 0 := by
  have he (z : Fin n) : (z ∈ S ∧ t.par z ∈ S) ↔ z ∈ S :=
    ⟨And.left,fun hz => ⟨hz,hp z hz⟩⟩
  rw [subtourSlack,internal,size_test,← add_sum_erase _ _ (mem_univ t.root),yes hr]
  simp only [he]
  ring

end Rooted
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
