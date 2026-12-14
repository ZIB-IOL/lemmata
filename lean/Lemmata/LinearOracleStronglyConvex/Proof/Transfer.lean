module

public import Lemmata.LinearOracleStronglyConvex.Proof.SimulationDefs
public import Mathlib.Tactic

/-! Transfer of a deterministic adaptive method along an answer translation: if the lifted oracle
factors through the original oracle, the simulating method reproduces the lifted transcript with
one original call per lifted call (`transfer_run`). -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof



/-! ### Transfer of methods along an answer translation -/

section Transfer
variable {Q A Q' A' Out Out' Ω : Type}

lemma rebuild_append (S : DeterministicAdaptiveStrategy Q A Out) (tr : Q → A' → A) (l : List A')
    (a' : A') :
    rebuild S tr (l ++ [a']) =
      rebuild S tr l ++ [tr (S.nextQuery (rebuild S tr l).length (rebuild S tr l)) a'] := by
  simp [rebuild, List.foldl_append]

@[simp] lemma transferStrategy_nextQuery (S : DeterministicAdaptiveStrategy Q A Out) (qmap : Q → Q')
    (tr : Q → A' → A) (omap : Out → Out') (t : ℕ) (h : List A') :
    (transferStrategy S qmap tr omap).nextQuery t h = qmap (S.nextQuery t (rebuild S tr h)) := rfl

@[simp] lemma transferStrategy_output (S : DeterministicAdaptiveStrategy Q A Out) (qmap : Q → Q')
    (tr : Q → A' → A) (omap : Out → Out') (h : List A') :
    (transferStrategy S qmap tr omap).output h = omap (S.output (rebuild S tr h)) := rfl

/-- If the lifted oracle factors through the original oracle, the simulation reproduces the
lifted transcript exactly, with one original call per lifted call. -/
theorem rebuild_transcript (S : DeterministicAdaptiveStrategy Q A Out) (qmap : Q → Q')
    (tr : Q → A' → A) (omap : Out → Out') (O : Ω → Q → A) (O' : Ω → Q' → A')
    (hO : ∀ ω q, O ω q = tr q (O' ω (qmap q))) (ω : Ω) (t : ℕ) :
    rebuild S tr ((transferStrategy S qmap tr omap).transcript O' ω t) = S.transcript O ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DeterministicAdaptiveStrategy.transcript_succ, rebuild_append, ih,
      DeterministicAdaptiveStrategy.transcript_succ, DeterministicAdaptiveStrategy.transcript_length,
      transferStrategy_nextQuery, ih, hO]

theorem transfer_run (S : DeterministicAdaptiveStrategy Q A Out) (qmap : Q → Q')
    (tr : Q → A' → A) (omap : Out → Out') (O : Ω → Q → A) (O' : Ω → Q' → A')
    (hO : ∀ ω q, O ω q = tr q (O' ω (qmap q))) (ω : Ω) (T : ℕ) :
    (transferStrategy S qmap tr omap).run O' ω T = omap (S.run O ω T) := by
  simp only [DeterministicAdaptiveStrategy.run]
  rw [transferStrategy_output, rebuild_transcript S qmap tr omap O O' hO ω T]

end Transfer


end Lemmata.LinearOracleStronglyConvex.Proof
