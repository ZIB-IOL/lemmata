module

public import Lemmata.ExtendedFormulations.Defs.MatchingProblem
public import Lemmata.ExtendedFormulations.Proof.Matching
public import Lemmata.ExtendedFormulations.Proof.Problem
public import Lemmata.ExtendedFormulations.Proof.RankAlgebra

@[expose] public section

/-!
# The matching problem on odd sets and its slack matrix

The slack of the objective function of an odd set `U` at a perfect matching depends only on the
number of crossing edges, so the slack matrix of `Matching*_ε` is the transpose of `S^{+ε}`. By
the factorization theorem an LP formulation with `r` inequalities gives a nonnegative
factorization of `S^{+ε}` with `r + 1` terms.
-/

namespace Lemmata.ExtendedFormulations

open Finset
open scoped Matrix

variable {V : Type*} [DecidableEq V]

/-- **The slack depends on the crossing edges only.** -/
theorem matching_slack_eq (ε : ℝ) (μ : V → V) (U : Finset V) :
    ((U.card : ℝ) - 1 + ε) / 2 - insideEdges μ U = ((crossing μ U : ℝ) - 1 + ε) / 2 := by
  rw [insideEdges_eq]
  ring

/-- The entries of the slack matrix are nonnegative. -/
theorem matchingSlack_nonneg {ε : ℝ} (hε : 0 ≤ ε) (μ : {μ : V → V // IsPerfectMatching μ})
    (U : {U : Finset V // Odd U.card}) : 0 ≤ matchingSlack V ε μ U := by
  have h : (1 : ℝ) ≤ crossing μ.1 U.1 := by exact_mod_cast one_le_crossing μ.2 U.2
  unfold matchingSlack
  linarith

/-- Every objective function of an odd set satisfies the soundness guarantee. -/
theorem isSoundInstance_oddSet (U : {U : Finset V // Odd U.card}) :
    IsSoundInstance 1
      (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
        insideEdges μ.1 U.1)
      (fun U => ((U.1.card : ℝ) - 1) / 2) U := fun μ => by
  simpa using insideEdges_le μ.2 U.2

/-- The slack matrix of the problem contains the matrix `S^{+ε}`. -/
theorem matchingSlack_eq_problemSlack (ε : ℝ) :
    matchingSlack V ε = (problemSlack 1
      (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
        insideEdges μ.1 U.1)
      (fun U => ((U.1.card : ℝ) - 1 + ε) / 2)
      (fun U => ((U.1.card : ℝ) - 1) / 2))ᵀ.submatrix id
        (fun U => ⟨U, isSoundInstance_oddSet U⟩) := by
  funext μ U
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, problemSlack, matchingSlack, id]
  rw [one_mul, matching_slack_eq]

namespace Proof

/-- **Formulations give factorizations.** The nonnegative rank of `S^{+ε}` is at most the
formulation complexity of `Matching*_ε` plus one. -/
theorem nonnegRank_matchingSlack_le (ε : ℝ) :
    nonnegRank (matchingSlack V ε) ≤ fcMatchingOddSets V ε + 1 := by
  unfold fcMatchingOddSets
  rw [Proof.fcLP_eq (one_ne_zero : (1 : ℝ) ≠ 0), matchingSlack_eq_problemSlack ε]
  exact (Proof.nonnegRank_submatrix_le _ _ _).trans
    ((Proof.nonnegRank_transpose _).le.trans (Proof.nonnegRank_le_lpRank_add_one _))

end Proof

end Lemmata.ExtendedFormulations
