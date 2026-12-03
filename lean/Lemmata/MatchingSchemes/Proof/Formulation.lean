module

public import Lemmata.MatchingSchemes.Proof.Rank

@[expose] public section

/-!
# The formulation complexity of the matching problem on odd sets

The slack matrix of the approximation problem `Matching*_ε` is the matrix `S^{+ε}`, and the
nonnegative rank of `S^{+ε}` is at most the formulation complexity plus one; both facts are in
the entry `extended-formulations-core`. Here are the trivial formulation and the lower bound.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations
open scoped Matrix

variable {V : Type*} [DecidableEq V]

/-- **The trivial formulation.** The formulation complexity of `Matching*_ε` is at most the
number of sets of vertices. -/
theorem fcMatchingOddSets_le [Fintype V] {ε : ℝ} (hε : 0 ≤ ε) :
    fcMatchingOddSets V ε ≤ 2 ^ Fintype.card V := by
  classical
  unfold fcMatchingOddSets
  rw [(problem_factorization (1 : ℝ) one_ne_zero _ _ _).1]
  set M := problemSlack 1
    (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges μ.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2) with hM
  have hM0 : ∀ i j, 0 ≤ M i j := by
    intro U μ
    have h := matchingSlack_nonneg hε μ U.1
    simp only [hM, problemSlack, one_mul]
    rw [matching_slack_eq]
    exact h
  have h1 := (lpRank_bounds M).1
  have h2 := (nonnegRank_le_card M hM0).1
  refine h1.trans (h2.trans ?_)
  have h3 : Fintype.card {f : {U : Finset V // Odd U.card} // IsSoundInstance 1
      (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
        insideEdges μ.1 U.1)
      (fun U => ((U.1.card : ℝ) - 1) / 2) f} ≤ 2 ^ Fintype.card V := by
    refine le_trans (Fintype.card_le_of_injective (fun f => f.1.1)
      (fun f g h => Subtype.ext (Subtype.ext h))) ?_
    rw [Fintype.card_finset]
  exact_mod_cast h3

universe u

/-- **The formulation complexity of `Matching*_ε`.** For every `0 ≤ ε < 1` there is a constant
`c > 0` such that, for all sufficiently large vertex sets with an even number `n` of elements,
every LP formulation of `Matching*_ε` has at least `2 ^ (c n) - 1` inequalities. -/
theorem fcMatchingOddSets_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      Even (Fintype.card V) → n₀ ≤ Fintype.card V →
        ∀ r : ℕ, fcMatchingOddSets V ε ≤ r → (2 : ℝ) ^ (c * Fintype.card V) ≤ r + 1 := by
  obtain ⟨c, hc, n₀, h⟩ := nonnegRank_matchingSlack_ge.{u} hε0 hε1
  refine ⟨c, hc, n₀, fun V _ _ hV hn r hr => ?_⟩
  have h2 := h V hV hn (r + 1) (by
    refine (Lemmata.ExtendedFormulations.Proof.nonnegRank_matchingSlack_le ε).trans ?_
    push_cast
    exact add_le_add_left hr 1)
  push_cast at h2
  exact h2

end Lemmata.MatchingSchemes
