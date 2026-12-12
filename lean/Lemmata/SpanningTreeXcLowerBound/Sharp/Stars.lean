module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Matrices
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias
public import Lemmata.SpanningTreeXcLowerBound.Proof.PlantedTree
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp

open Lemmata.SpanningTreeMinSplit SimpleGraph
open scoped Classical
noncomputable section

/-! The parent-map construction for trees of height at most two. -/
namespace TwoLevel

variable {n : ℕ} (t : Fin n) (p : Fin n → Fin n)

def edges : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase t).image fun v => s(v, p v)

def graph : SimpleGraph (Fin n) := fromEdgeSet (edges t p : Set _)

variable (hp : ∀ v, p (p v) = t)
include hp

theorem ne_parent (v : Fin n) (hv : v ≠ t) : v ≠ p v := by
  intro h
  apply hv
  simpa [← h] using hp v

theorem no_swap {v z : Fin n} (hv : v ≠ t) (h : z = p v) : v ≠ p z := by
  intro h'
  exact hv (h'.trans ((congrArg p h).trans (hp v)))

theorem graph_edges : (graph t p).edgeSet = (edges t p : Set _) := by
  rw [graph, edgeSet_fromEdgeSet]
  ext e
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
  exact fun hd => ne_parent t p hp v (Finset.mem_erase.mp hv).1
    (Sym2.mk_isDiag_iff.mp hd)

theorem adj_parent (v : Fin n) (hv : v ≠ t) : (graph t p).Adj v (p v) := by
  rw [graph, fromEdgeSet_adj]
  exact ⟨Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩, ne_parent t p hp v hv⟩

theorem radius (v : Fin n) :
    v = t ∨ (graph t p).Adj t v ∨ ∃ u, (graph t p).Adj t u ∧ (graph t p).Adj u v := by
  by_cases hv : v = t
  · exact Or.inl hv
  have he := (adj_parent t p hp v hv).symm
  by_cases h : p v = t
  · exact Or.inr (Or.inl (by simpa [h] using he))
  · exact Or.inr (Or.inr ⟨p v, by simpa [hp v] using
      (adj_parent t p hp (p v) h).symm, he⟩)

theorem graph_tree : (graph t p).IsTree := by
  have conn : (graph t p).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨t, fun v => ?_⟩
    rcases radius t p hp v with h | h | ⟨u, hu, hv⟩
    · subst v; exact .refl _
    · exact h.reachable
    · exact hu.reachable.trans hv.reachable
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  rw [graph_edges t p hp, Finset.coe_sort_coe, Nat.card_eq_finsetCard]
  have hi : (edges t p).card ≤ (Finset.univ.erase t).card := Finset.card_image_le
  have he := Finset.card_erase_add_one (Finset.mem_univ t)
  simpa using (show (edges t p).card + 1 ≤ (Finset.univ : Finset (Fin n)).card by omega)

def tree : Tree n := ⟨graph t p, graph_tree t p hp⟩

theorem radiusTwo : RadiusTwo (tree t p hp) := ⟨t, radius t p hp⟩

/-- Each internal edge is counted once, at its child. -/
theorem internal (S : Finset (Fin n)) :
    (∑ e ∈ S.sym2, edgeValue (tree t p hp) e) =
      (((S.erase t).filter fun v => p v ∈ S).card : ℝ) := by
  simp only [edgeValue, ExtendedFormulations.graphIncidence, tree, graph_edges t p hp]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  apply Finset.card_bij (fun v _ => s(v, p v))
  · intro v hv
    obtain ⟨hv, hpv⟩ := Finset.mem_filter.mp hv
    obtain ⟨ht, hv⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hv, hpv⟩,
      Finset.mem_image.mpr ⟨v, by simp [ht], rfl⟩⟩
  · intro v hv z _ he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · exact (no_swap t p hp (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
        h.2.symm h.1).elim
  · intro e he
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs, hpv⟩ := Finset.mk_mem_sym2_iff.mp hm
    exact ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hs⟩, hpv⟩, rfl⟩

theorem zero_by_erase (S : Finset (Fin n)) (z : Fin n) (hz : z ∈ S)
    (eq : ((S.erase t).filter fun v => p v ∈ S) = S.erase z) :
    subtourSlack (tree t p hp) S = 0 := by
  rw [subtourSlack, internal t p hp, eq]
  have h : S.card = (S.erase z).card + 1 := (Finset.card_erase_add_one hz).symm
  rw [h]
  push_cast
  ring

end TwoLevel

namespace AuxBroom

variable {n : ℕ} (X D : Finset (Fin n)) (f : Fin n → Fin n) (s : Spine n)

/-- Keep the double broom off `D`; each auxiliary center is attached to `t`. -/
def parent (v : Fin n) : Fin n :=
  if v = s.t then s.t
  else if v ∈ D then if f v = v then s.t else f v
  else s.par Xᶜ v

theorem parent_eq_spine {v : Fin n} (hvt : v ≠ s.t) (hvD : v ∉ D) :
    parent X D f s v = s.par Xᶜ v := by
  simp [parent, hvt, hvD]

theorem parent_parent
    (hf : ∀ v ∈ D, f v ∈ D ∧ f (f v) = f v) (hd : Disjoint X D)
    (ha : s.a ∈ X) (hb : s.b ∈ X) (ht : s.t ∈ X) (v : Fin n) :
    parent X D f s (parent X D f s v) = s.t := by
  have haD : s.a ∉ D := Finset.disjoint_left.mp hd ha
  have hbD : s.b ∉ D := Finset.disjoint_left.mp hd hb
  have htD : s.t ∉ D := Finset.disjoint_left.mp hd ht
  have hpa : parent X D f s s.a = s.t := by simp [parent, s.at', haD, Spine.par]
  have hpb : parent X D f s s.b = s.t := by simp [parent, s.bt, hbD, Spine.par]
  have hpt : parent X D f s s.t = s.t := by simp [parent]
  by_cases hvt : v = s.t
  · simp [hvt, hpt]
  by_cases hvD : v ∈ D
  · obtain ⟨hfvD, hff⟩ := hf v hvD
    have hfvt : f v ≠ s.t := fun h => htD (h ▸ hfvD)
    by_cases hfv : f v = v
    · simp [parent, hvt, hvD, hfv]
    · simp [parent, hvt, hvD, hfv, hfvt, hfvD, hff]
  · rw [parent_eq_spine X D f s hvt hvD]
    unfold Spine.par
    split_ifs <;> assumption

/-- Rows avoiding the auxiliary vertices have exactly the original broom slack. -/
theorem slack_eq_spine (hp : ∀ v, parent X D f s (parent X D f s v) = s.t)
    (S : Finset (Fin n)) (hSD : ∀ v ∈ S, v ∉ D) :
    subtourSlack (TwoLevel.tree s.t (parent X D f s) hp) S =
      subtourSlack (s.tree Xᶜ) S := by
  have h : ((S.erase s.t).filter fun v => parent X D f s v ∈ S) =
      ((S.erase s.t).filter fun v => s.par Xᶜ v ∈ S) := by
    apply Finset.filter_congr
    intro v hv
    rw [parent_eq_spine X D f s (Finset.mem_erase.mp hv).1
      (hSD v (Finset.mem_erase.mp hv).2)]
  rw [subtourSlack, subtourSlack, TwoLevel.internal, Spine.internal, h]

end AuxBroom

/-- A double broom with an arbitrary auxiliary star forest still has radius at most two.
The four row classes have, respectively, slack one and slack zero. -/
theorem broom_with_aux {n : ℕ} (X D : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v ∈ D, f v ∈ D ∧ f (f v) = f v) (hd : Disjoint X D) (s : Spine n)
    (ha : s.a ∈ X) (hb : s.b ∈ X) (ht : s.t ∈ X) :
    ∃ T : Tree n, RadiusTwo T ∧
      (∀ S : Finset (Fin n), S ⊆ X → s.a ∈ S → s.b ∈ S → s.t ∉ S →
        subtourSlack T S = 1) ∧
      (∀ S : Finset (Fin n), S ⊆ X → s.b ∈ S → (s.a ∉ S ∨ s.t ∈ S) →
        subtourSlack T S = 0) ∧
      (∀ S : Finset (Fin n), s.a ∈ S →
        (∀ v ∈ S, v = s.a ∨ (v ∉ X ∧ v ∉ D)) → subtourSlack T S = 0) ∧
      (∀ S : Finset (Fin n), ∀ c ∈ S, S ⊆ D → (∀ v ∈ S, f v = c) →
        subtourSlack T S = 0) := by
  let p := AuxBroom.parent X D f s
  have hp : ∀ v, p (p v) = s.t := AuxBroom.parent_parent X D f s hf hd ha hb ht
  let T := TwoLevel.tree s.t p hp
  have hXD {v : Fin n} (hv : v ∈ X) : v ∉ D := Finset.disjoint_left.mp hd hv
  have hslack (S : Finset (Fin n)) (hSD : ∀ v ∈ S, v ∉ D) :
      subtourSlack T S = subtourSlack (s.tree Xᶜ) S :=
    AuxBroom.slack_eq_spine X D f s hp S hSD
  refine ⟨T, TwoLevel.radiusTwo s.t p hp, ?_, ?_, ?_, ?_⟩
  · intro S hSX hSa hSb hSt
    rw [hslack S (fun _ hv => hXD (hSX hv))]
    apply s.planted_slack Xᶜ S hSa hSb hSt
    intro v hv _
    simpa using hSX hv
  · intro S hSX hSb hAlt
    rw [hslack S (fun _ hv => hXD (hSX hv))]
    by_cases hSa : s.a ∈ S
    · exact s.zero_spine Xᶜ S hSa hSb (hAlt.resolve_left (fun h => h hSa))
    · apply s.zero_big Xᶜ S hSb hSa
      intro v hv _ _
      simpa using hSX hv
  · intro S hSa hS
    have hSD : ∀ v ∈ S, v ∉ D := by
      intro v hv
      rcases hS v hv with rfl | hv'
      · exact hXD ha
      · exact hv'.2
    rw [hslack S hSD]
    apply s.zero_small Xᶜ S hSa
    · intro hSb
      rcases hS s.b hSb with h | h
      · exact s.ab h.symm
      · exact h.1 hb
    · intro v hv hva _
      exact Finset.mem_compl.mpr ((hS v hv).resolve_left hva).1
  · intro S c hc hSD hfc
    have htS : s.t ∉ S := fun h => hXD ht (hSD h)
    apply TwoLevel.zero_by_erase s.t p hp S c hc
    ext v
    by_cases hv : v ∈ S
    · have hvt : v ≠ s.t := fun h => htS (h ▸ hv)
      have hvD : v ∈ D := hSD hv
      have hfv := hfc v hv
      by_cases hvc : v = c
      · subst v
        simp [p, AuxBroom.parent, hvt, hvD, hfv, htS]
      · simp [p, AuxBroom.parent, hvt, hvD, hfv, hvc, Ne.symm hvc, hv, hc]
    · simp [hv]

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
