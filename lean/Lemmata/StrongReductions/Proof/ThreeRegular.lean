module

public import Lemmata.StrongReductions.Proof.Cycle

@[expose] public section

/-!
# Matching on a 3-regular graph

A perfect matching of the complete graph on `2m + 2` points lifts to a perfect matching of the
graph `D`: the edge `{v, u}` becomes the edge between the two cycles of `v` and `u`, and the
rest of every cycle, a path with an even number of vertices, is matched along the cycle. The
number of edges of the lifted matching inside the cycles of a set `U` of points is `m |U|` plus
the number of edges of the matching inside `U`.
-/

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations
open Lemmata.MatchingSchemes hiding IsPerfectMatching crossing insideEdges matchingSlack
  fcMatchingOddSets

variable {m : ℕ}

/-- The index of the partner `μ v` of `v` among the points other than `v`. -/
noncomputable def partnerIndex (μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))
    (v : Fin (2 * m + 1 + 1)) : Fin (2 * m + 1) :=
  if h : μ v ≠ v then Classical.choose (Fin.exists_succAbove_eq h) else 0

/-- The lift of a perfect matching of the complete graph to the graph `D`. -/
noncomputable def liftMatching (μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))
    (a : Fin (2 * m + 1 + 1) × Fin (2 * m + 1)) : Fin (2 * m + 1 + 1) × Fin (2 * m + 1) :=
  if a.2 = partnerIndex μ a.1 then (μ a.1, partnerIndex μ (μ a.1))
  else (a.1, pathPartner (partnerIndex μ a.1) a.2)

namespace Proof

variable {μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1)}

theorem succAbove_partnerIndex (hμ : IsPerfectMatching μ) (v : Fin (2 * m + 1 + 1)) :
    v.succAbove (partnerIndex μ v) = μ v := by
  unfold partnerIndex
  split_ifs with h
  · exact Classical.choose_spec (Fin.exists_succAbove_eq h)
  · exact absurd (hμ.2 v) h

theorem odd_length (m : ℕ) : (2 * m + 1) % 2 = 1 := by
  omega

theorem liftMatching_of_eq (μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))
    (v : Fin (2 * m + 1 + 1)) :
    liftMatching μ (v, partnerIndex μ v) = (μ v, partnerIndex μ (μ v)) := by
  simp [liftMatching]

theorem liftMatching_of_ne (μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))
    {v : Fin (2 * m + 1 + 1)} {i : Fin (2 * m + 1)} (h : i ≠ partnerIndex μ v) :
    liftMatching μ (v, i) = (v, pathPartner (partnerIndex μ v) i) := by
  simp [liftMatching, h]

/-- The lift of a perfect matching is a perfect matching. -/
theorem isPerfectMatching_liftMatching (hμ : IsPerfectMatching μ) :
    IsPerfectMatching (liftMatching μ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, i⟩
    by_cases h : i = partnerIndex μ v
    · subst h
      rw [liftMatching_of_eq, liftMatching_of_eq, hμ.1 v]
    · rw [liftMatching_of_ne μ h,
        liftMatching_of_ne μ (pathPartner_ne_left (odd_length m) h),
        pathPartner_pathPartner (odd_length m)]
  · rintro ⟨v, i⟩
    by_cases h : i = partnerIndex μ v
    · subst h
      rw [liftMatching_of_eq]
      intro heq
      exact hμ.2 v (congrArg Prod.fst heq)
    · rw [liftMatching_of_ne μ h]
      intro heq
      exact pathPartner_ne_self (odd_length m) h (congrArg Prod.snd heq)

/-- The lift of a perfect matching consists of edges of the graph `D`. -/
theorem adj_liftMatching (hμ : IsPerfectMatching μ) (a : Fin (2 * m + 1 + 1) × Fin (2 * m + 1)) :
    (cycleMatchingGraph m).Adj a (liftMatching μ a) := by
  obtain ⟨v, i⟩ := a
  by_cases h : i = partnerIndex μ v
  · subst h
    rw [liftMatching_of_eq]
    refine Or.inr ⟨(succAbove_partnerIndex hμ v).symm, ?_⟩
    change v = (μ v).succAbove (partnerIndex μ (μ v))
    rw [succAbove_partnerIndex hμ (μ v), hμ.1 v]
  · rw [liftMatching_of_ne μ h]
    exact Or.inl ⟨rfl, (pathPartner_ne_self (odd_length m) h).symm, pathPartner_adj h⟩

/-- The vertices of the cycles of the points in `U`. -/
def cycles (U : Finset (Fin (2 * m + 1 + 1))) :
    Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1)) :=
  U ×ˢ Finset.univ

theorem card_cycles (U : Finset (Fin (2 * m + 1 + 1))) :
    (cycles U).card = U.card * (2 * m + 1) := by
  rw [cycles, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- The number of vertices in the cycles of `U` whose partner in the lifted matching is again
in these cycles. -/
theorem card_filter_liftMatching (μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))
    (U : Finset (Fin (2 * m + 1 + 1))) :
    ((cycles U).filter fun a => liftMatching μ a ∈ cycles U).card =
      U.card * (2 * m) + (U.filter fun v => μ v ∈ U).card := by
  classical
  have hmem : ∀ a : Fin (2 * m + 1 + 1) × Fin (2 * m + 1), a ∈ cycles U ↔ a.1 ∈ U := fun a => by
    simp [cycles]
  have hs : ∑ a ∈ cycles U, (if liftMatching μ a ∈ cycles U then 1 else 0) =
      ∑ v ∈ U, ∑ i : Fin (2 * m + 1), if liftMatching μ (v, i) ∈ cycles U then 1 else 0 :=
    Finset.sum_product U Finset.univ _
  rw [Finset.card_filter, hs]
  have key : ∀ v ∈ U, (∑ i : Fin (2 * m + 1),
      if liftMatching μ (v, i) ∈ cycles U then 1 else 0) =
        2 * m + if μ v ∈ U then 1 else 0 := by
    intro v hv
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (partnerIndex μ v))]
    have h1 : (if liftMatching μ (v, partnerIndex μ v) ∈ cycles U then 1 else 0) =
        if μ v ∈ U then 1 else 0 := by
      simp only [liftMatching_of_eq, hmem]
    have h2 : ∑ i ∈ Finset.univ.erase (partnerIndex μ v),
        (if liftMatching μ (v, i) ∈ cycles U then 1 else 0) = 2 * m := by
      have h3 : ∀ i ∈ Finset.univ.erase (partnerIndex μ v),
          (if liftMatching μ (v, i) ∈ cycles U then 1 else 0) = 1 := by
        intro i hi
        simp only [liftMatching_of_ne μ (Finset.ne_of_mem_erase hi), hmem, hv, ↓reduceIte]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      simp
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_filter]
  simp [mul_comm]

/-- The value of the lifted matching on the cycles of `U`. -/
theorem insideEdges_liftMatching (μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))
    (U : Finset (Fin (2 * m + 1 + 1))) :
    insideEdges (liftMatching μ) (cycles U) = (U.card : ℝ) * m + insideEdges μ U := by
  unfold insideEdges
  rw [card_filter_liftMatching μ]
  push_cast
  ring

/-- The matching problem on the complete graph, restricted to the odd sets, reduces to the
matching problem on the graph `D`. -/
theorem fcMatchingOddSets_le (m : ℕ) (ε : ℝ) :
    fcMatchingOddSets (Fin (2 * m + 1 + 1)) (1 - ε) ≤ fcMatchingGraph (cycleMatchingGraph m) ε := by
  unfold fcMatchingOddSets fcMatchingGraph
  refine (map_reduction 1 1 one_ne_zero one_ne_zero _ _ _ _ _ _
    (fun U : {U : Finset (Fin (2 * m + 1 + 1)) // Odd U.card} => cycles U.1)
    (fun μ : {μ : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1) // IsPerfectMatching μ} =>
      (⟨liftMatching μ.1, isPerfectMatching_liftMatching μ.2, adj_liftMatching μ.2⟩ :
        PerfectMatchingOf (cycleMatchingGraph m)))
    (fun _ => 1) (fun _ => 0) fun U _ => ⟨fun μ' => ?_, zero_le_one, le_rfl, fun μ => ?_⟩).1
  · rw [one_mul, one_mul]
    exact le_ciSup (Set.finite_range fun μ' : PerfectMatchingOf (cycleMatchingGraph m) =>
      insideEdges μ'.1 (cycles U.1)).bddAbove μ'
  · obtain ⟨a, ha⟩ := U.2
    have h1 : (cycles U.1).card / 2 = 2 * a * m + a + m := by
      rw [card_cycles, ha]
      have e : (2 * a + 1) * (2 * m + 1) = 2 * (2 * a * m + a + m) + 1 := by ring
      rw [e]
      omega
    rw [insideEdges_liftMatching μ.1, h1, ha]
    push_cast
    ring

/-- **Matching on a 3-regular graph.** For `0 < ε ≤ 1` there are `c > 0` and `m₀` such that for
`m ≥ m₀` every linear program for the matching problem on the graph `D` with the completeness
guarantee `⌊|U| / 2⌋ + (1 - ε) / 2` has at least `2 ^ (c (2m + 2)) - 1` inequalities. -/
theorem matching_threeRegular (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ (c * (2 * m + 2)) →
        (k : ℕ∞) < fcMatchingGraph (cycleMatchingGraph m) ε := by
  obtain ⟨c, hc, n₀, h⟩ := matchingOddSets_lower.{0} (1 - ε) (by linarith) (by linarith)
  refine ⟨c, hc, n₀, fun m hm k hk => ?_⟩
  have hcard : Fintype.card (Fin (2 * m + 1 + 1)) = 2 * m + 2 := by
    rw [Fintype.card_fin]
  have h1 := h (Fin (2 * m + 1 + 1)) (by rw [hcard]; exact ⟨m + 1, by ring⟩)
    (by rw [hcard]; omega) k (by
      rw [hcard]
      push_cast
      exact hk)
  exact lt_of_lt_of_le h1 (fcMatchingOddSets_le m ε)

end Proof

end Lemmata.StrongReductions
