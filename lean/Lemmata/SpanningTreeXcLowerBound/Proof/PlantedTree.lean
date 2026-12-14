module

public import Lemmata.SpanningTreeMinSplit.FullSlack
public import Mathlib
-- As in `SpanningTreeSymmetricEF.GraphBridge`: the published API of `spanning-tree-min-split`
-- hides the bodies of `subtourSlack` and `edgeValue`; this supplemental import permits
-- kernel-checked unfolding. The public dependencies are the modules imported above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
/-! Graph realization of the planted a--t--b column, on actual `Fin n` tree vertices. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.SpanningTreeMinSplit SimpleGraph
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

structure Spine (n : ℕ) where
  a : Fin n
  b : Fin n
  t : Fin n
  ab : a ≠ b
  at' : a ≠ t
  bt : b ≠ t

namespace Spine
variable {n : ℕ} (s : Spine n) (P : Finset (Fin n))

/-- P determines the leaf side only; the two hubs always attach to t. -/
def par (v : Fin n) : Fin n := if v = s.a ∨ v = s.b then s.t else if v ∈ P then s.a else s.b

def edges : Finset (Sym2 (Fin n)) := (Finset.univ.erase s.t).image fun v => s(v, s.par P v)

def graph : SimpleGraph (Fin n) := fromEdgeSet (s.edges P : Set _)

theorem par_ne (v : Fin n) (hv : v ≠ s.t) : v ≠ s.par P v := by
  unfold par; split_ifs <;> grind

theorem no_swap {v z : Fin n} (hv : v ≠ s.t) (hz : z ≠ s.t) (h : z = s.par P v) : v ≠ s.par P z := by
  unfold par at *; split_ifs at * <;> grind

theorem graph_edges : (s.graph P).edgeSet = (s.edges P : Set _) := by
  rw [graph, edgeSet_fromEdgeSet]
  ext e
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  exact fun hd => s.par_ne P v (Finset.mem_erase.mp hv).1 (Sym2.mk_isDiag_iff.mp hd)

theorem adj_par (v : Fin n) (hv : v ≠ s.t) : (s.graph P).Adj v (s.par P v) := by
  rw [graph, fromEdgeSet_adj]
  exact ⟨Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩, s.par_ne P _ hv⟩

theorem graph_tree : (s.graph P).IsTree := by
  have ha : (s.graph P).Reachable s.t s.a := by
    simpa [par] using (s.adj_par P s.a s.at').symm.reachable
  have hb : (s.graph P).Reachable s.t s.b := by
    simpa [par] using (s.adj_par P s.b s.bt).symm.reachable
  have conn : (s.graph P).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨s.t, fun v => ?_⟩
    by_cases ht : v = s.t
    · subst v; exact .refl _
    by_cases hh : v = s.a ∨ v = s.b
    · rcases hh with rfl | rfl <;> assumption
    have he := (s.adj_par P v ht).symm.reachable
    by_cases hp : v ∈ P
    · exact ha.trans (by simpa [par, hh, hp] using he)
    · exact hb.trans (by simpa [par, hh, hp] using he)
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  rw [s.graph_edges, Finset.coe_sort_coe, Nat.card_eq_finsetCard]
  have hi : (s.edges P).card ≤ (Finset.univ.erase s.t).card := Finset.card_image_le
  have he := Finset.card_erase_add_one (Finset.mem_univ s.t)
  simpa using (show (s.edges P).card + 1 ≤ (Finset.univ : Finset (Fin n)).card by omega)

def tree : Tree n := ⟨s.graph P, s.graph_tree P⟩

/-- Count internal edges without making any case split on whether t belongs to S. -/
theorem internal (S : Finset (Fin n)) :
    (∑ e ∈ S.sym2, edgeValue (s.tree P) e) =
      (((S.erase s.t).filter fun v => s.par P v ∈ S).card : ℝ) := by
  classical
  simp only [edgeValue, ExtendedFormulations.graphIncidence, tree, graph_edges]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  apply Finset.card_bij (fun v _ => s(v, s.par P v))
  · intro v hv
    obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨ht,hv⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hv,hp⟩,
      Finset.mem_image.mpr ⟨v, by simp [ht], rfl⟩⟩
  · intro v hv z hz he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · exact (s.no_swap P (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
        (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1 h.2.symm h.1).elim
  · intro e he
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs,hp⟩ := Finset.mk_mem_sym2_iff.mp hm
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,hs⟩,hp⟩,rfl⟩

/-- Exactly the planted unit entry (no assumption about the unmarked leaves). -/
theorem planted_slack (S : Finset (Fin n)) (ha : s.a ∈ S) (hb : s.b ∈ S) (ht : s.t ∉ S)
    (hp : ∀ v ∈ S, v ≠ s.a → v ∉ P) : subtourSlack (s.tree P) S = 1 := by
  rw [subtourSlack, s.internal]
  have eq : ((S.erase s.t).filter fun v => s.par P v ∈ S) = (S.erase s.a).erase s.b := by
    apply Finset.ext; intro v
    rw [Finset.mem_filter]
    simp only [Finset.mem_erase, par]; split_ifs <;> grind
  rw [eq]
  have h1 := Finset.card_erase_add_one ha
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨s.ab.symm,hb⟩ : s.b ∈ S.erase s.a)
  have h : S.card = ((S.erase s.a).erase s.b).card + 2 := by omega
  rw [h]; push_cast; ring

/-- The sole vertex of S not contributing an internal parent edge determines zero slack. -/
private theorem zero_by_erase (S : Finset (Fin n)) (z : Fin n) (hz : z ∈ S)
    (eq : ((S.erase s.t).filter fun v => s.par P v ∈ S) = S.erase z) :
    subtourSlack (s.tree P) S = 0 := by
  rw [subtourSlack, s.internal, eq]
  have h : S.card = (S.erase z).card + 1 := (Finset.card_erase_add_one hz).symm
  rw [h]; push_cast; ring

theorem zero_spine (S : Finset (Fin n)) (ha : s.a ∈ S) (hb : s.b ∈ S) (ht : s.t ∈ S) :
    subtourSlack (s.tree P) S = 0 := by
  apply s.zero_by_erase P S s.t ht
  apply Finset.ext; intro v; rw [Finset.mem_filter]
  simp only [par]; split_ifs <;> simp_all

/-- Works for either side, with its own hub. The promise on leaf parents is local to S. -/
theorem zero_side (S : Finset (Fin n)) (z : Fin n) (hz : z ∈ S)
    (hpz : s.par P z = s.t) (hp : ∀ v ∈ S, v ≠ z → v ≠ s.t → s.par P v = z) :
    subtourSlack (s.tree P) S = 0 := by
  by_cases ht : s.t ∈ S
  · apply s.zero_by_erase P S s.t ht
    apply Finset.ext; intro v; rw [Finset.mem_filter]; simp only [Finset.mem_erase]; grind
  · apply s.zero_by_erase P S z hz
    apply Finset.ext; intro v; rw [Finset.mem_filter]; simp only [Finset.mem_erase]; grind

/-- Every row through the small hub in its side plus the middle is forbidden. -/
theorem zero_small (S : Finset (Fin n)) (ha : s.a ∈ S) (hb : s.b ∉ S)
    (hside : ∀ v ∈ S, v ≠ s.a → v ≠ s.t → v ∈ P) : subtourSlack (s.tree P) S = 0 := by
  apply s.zero_side P S s.a ha (by simp [par])
  intro v hv hva hvt
  have hvb : v ≠ s.b := fun eq => hb (eq ▸ hv)
  simp [par, hva, hvb, hside v hv hva hvt]

theorem zero_big (S : Finset (Fin n)) (hb : s.b ∈ S) (ha : s.a ∉ S)
    (hside : ∀ v ∈ S, v ≠ s.b → v ≠ s.t → v ∉ P) : subtourSlack (s.tree P) S = 0 := by
  apply s.zero_side P S s.b hb (by simp [par])
  intro v hv hvb hvt
  have hva : v ≠ s.a := fun eq => ha (eq ▸ hv)
  simp [par, hva, hvb, hside v hv hvb hvt]

end Spine
end
end Lemmata.SpanningTreeXcLowerBound
