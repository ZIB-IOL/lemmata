module

public import Lemmata.StrongReductions.Proof.ThreeRegular

@[expose] public section

/-!
# Degrees, and the guarantee that is easy

Every vertex of the graph `D` has exactly three neighbours: its successor and its predecessor on
its cycle and one vertex on another cycle. For the completeness guarantee `⌊|U| / 2⌋ + 1 / 2`
the matching problem on any graph has a linear program with a number of inequalities that is
quadratic in the number of vertices, because the slack is half the number of edges of the
matching that leave `U`, up to a nonnegative constant.
-/

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations
open Lemmata.MatchingSchemes hiding IsPerfectMatching crossing insideEdges matchingSlack
  fcMatchingOddSets

namespace Proof

variable {m : ℕ}

/-- The neighbours of a vertex of the graph `D`. -/
theorem neighborSet_cycleMatchingGraph (hm : 1 ≤ m) (v : Fin (2 * m + 1 + 1))
    (i : Fin (2 * m + 1)) :
    ∃ j, (cycleMatchingGraph m).neighborSet (v, i) =
      {(v, cycSucc i), (v, cycPred i), (v.succAbove i, j)} := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne v i).symm
  refine ⟨j, ?_⟩
  have hi : i ≠ cycPred i := fun h => by
    have h1 := cycSucc_cycPred i
    rw [← h] at h1
    exact cycSucc_ne (by omega) i h1
  ext ⟨u, k⟩
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro (⟨h1, -, h3 | h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h3.symm⟩
    · refine Or.inr (Or.inl ⟨h1.symm, ?_⟩)
      have h4 : cycSucc k = i := h3
      rw [← h4, cycPred_cycSucc]
    · have h1' : u = v.succAbove i := h1
      have h2' : v = u.succAbove k := h2
      refine Or.inr (Or.inr ⟨h1', ?_⟩)
      subst h1'
      exact Fin.succAbove_right_injective (h2'.symm.trans hj.symm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, (cycSucc_ne (by omega) i).symm, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, hi, Or.inr (cycSucc_cycPred i)⟩
    · exact Or.inr ⟨rfl, hj.symm⟩

/-- The graph `D` is 3-regular. -/
theorem ncard_neighborSet_cycleMatchingGraph (hm : 1 ≤ m)
    (a : Fin (2 * m + 1 + 1) × Fin (2 * m + 1)) :
    ((cycleMatchingGraph m).neighborSet a).ncard = 3 := by
  obtain ⟨v, i⟩ := a
  obtain ⟨j, hj⟩ := neighborSet_cycleMatchingGraph hm v i
  rw [hj]
  refine Set.ncard_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    exact cycSucc_ne_cycPred (by omega) i (congrArg Prod.snd h)
  · intro h
    exact Fin.succAbove_ne v i (congrArg Prod.fst h).symm
  · intro h
    exact Fin.succAbove_ne v i (congrArg Prod.fst h).symm

/-- For the completeness guarantee `⌊|U| / 2⌋ + 1 / 2` the matching problem on a graph with `n`
vertices has a linear program with at most `n²` inequalities. -/
theorem fcMatchingGraph_zero_le {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    fcMatchingGraph G 0 ≤ ((Fintype.card W ^ 2 : ℕ) : ℕ∞) := by
  unfold fcMatchingGraph
  rw [(problem_factorization 1 one_ne_zero _ _ _).1]
  have h := (lpRank_spec (problemSlack 1
    (fun (U : Finset W) (μ : PerfectMatchingOf G) => insideEdges μ.1 U)
    (fun U => ((U.card / 2 : ℕ) : ℝ) + (1 - 0) / 2) (matchingOpt G))).2 (κ := W × W)
    (fun U p => if p.1 ∈ U.1 ∧ p.2 ∉ U.1 then 1 / 2 else 0)
    (fun p μ => if μ.1 p.1 = p.2 then 1 else 0)
    (fun U => ((U.1.card / 2 : ℕ) : ℝ) + 1 / 2 - (U.1.card : ℝ) / 2) ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod] at h
    rw [pow_two]
    exact h
  · intro U p
    dsimp only
    split_ifs <;> norm_num
  · intro p μ
    dsimp only
    split_ifs <;> norm_num
  · intro U
    have h1 : U.1.card ≤ 2 * (U.1.card / 2) + 1 := by omega
    have h2 : (U.1.card : ℝ) ≤ 2 * ((U.1.card / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  · intro U μ
    have hsum : ∑ p : W × W, (if p.1 ∈ U.1 ∧ p.2 ∉ U.1 then (1 / 2 : ℝ) else 0) *
        (if μ.1 p.1 = p.2 then 1 else 0) =
          ((U.1.filter fun v => μ.1 v ∉ U.1).card : ℝ) / 2 := by
      rw [Fintype.sum_prod_type]
      have e : ∀ a : W, ∑ b : W, (if a ∈ U.1 ∧ b ∉ U.1 then (1 / 2 : ℝ) else 0) *
          (if μ.1 a = b then 1 else 0) = if a ∈ U.1 ∧ μ.1 a ∉ U.1 then 1 / 2 else 0 := by
        intro a
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      have e2 : (U.1.filter fun v => μ.1 v ∉ U.1) =
          Finset.univ.filter fun a => a ∈ U.1 ∧ μ.1 a ∉ U.1 := by
        ext a
        simp
      rw [Finset.sum_congr rfl fun a _ => e a, e2, Finset.card_filter]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> norm_num
    have hcard := Finset.card_filter_add_card_filter_not (s := U.1) fun v => μ.1 v ∈ U.1
    have hcard' : ((U.1.filter fun v => μ.1 v ∈ U.1).card : ℝ) +
        (U.1.filter fun v => μ.1 v ∉ U.1).card = U.1.card := by
      exact_mod_cast hcard
    change 1 * (((U.1.card / 2 : ℕ) : ℝ) + (1 - 0) / 2 - insideEdges μ.1 U.1) = _
    rw [hsum]
    unfold insideEdges
    linarith

end Proof

end Lemmata.StrongReductions
