module

public import Lemmata.RollingBallRegret.Unknown.LowerStatement
public import Lemmata.RollingBallRegret.AdaptiveMinimax
public import Mathlib.Tactic

/-! Realized histories with oblivious convex feedback. The oracle can be
queried adaptively within a round, before the next gradient is revealed. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Minimax
variable {n T m : ℕ} {D L r : ℝ} {S : Type*} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

namespace Oblivious
variable (e : Oblivious n T D L r) (P : Strategy (Space n) m)

theorem run_loss (t : ℕ) : ((e.game m).run P t).loss = (e.loss t).value :=
  congrArg Feedback.loss ((e.game m).run_feedback P t)

theorem run_gradient (t : ℕ) :
    ((e.game m).trace P t).2 = (e.loss t).gradient ((e.game m).run P t).play :=
  congrArg Feedback.gradient ((e.game m).run_feedback P t)

/-- The entire current reply array is determined by the past. -/
theorem measurable_round (A : RandomStrategy S n m) (t : ℕ) :
    Measurable (fun s => (e.game m).trace (A.policy s) t) ∧
    Measurable (fun s => ((e.game m).run (A.policy s) t).play) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hp : Measurable (fun s => fun i : Fin t => (e.game m).trace (A.policy s) i) :=
      Measurable.of_eval fun i => (ih i i.isLt).1
    -- The slot lemma uses only the oracle of its linear instance.
    let E : Instance n T D L r := ⟨e.body, e.oracle, e.measurable_oracle,
      fun j => (e.loss j).gradient 0, fun j hj => e.bounded j hj 0⟩
    have hq : Measurable (fun s => ((e.game m).trace (A.policy s) t).1) := by
      change Measurable (fun s => ((e.game m).run (A.policy s) t).reply)
      simp_rw [AdaptiveInstance.replies]
      exact Measurable.of_eval fun j => A.measurable_slots E t hp j
    have hx : Measurable (fun s => ((e.game m).run (A.policy s) t).play) := by
      simp_rw [AdaptiveInstance.play_position]
      by_cases ht : t = 0
      · simp [Strategy.position, ht]
      simp only [Strategy.position, ite_eq_right ht]
      exact (A.play_joint t).comp (measurable_id.prodMk (hp.prodMk hq))
    have hg : Measurable (fun s => ((e.game m).trace (A.policy s) t).2) := by
      simp_rw [e.run_gradient]
      exact (e.loss t).measurable.comp hx
    exact ⟨hq.prodMk hg, hx⟩

/-- Two paths on the same selector agree through the current calls and
play whenever their earlier feedback maps agree. -/
theorem before_feedback (F : ℕ → Loss n)
    (hF : ∀ t < T, ∀ x, ‖(F t).gradient x‖ ≤ L)
    (t : ℕ) (h : ∀ j < t, (e.loss j).gradient = (F j).gradient) :
    let e' := { e with loss := F, bounded := hF }
    ((e.game m).run P t).toVisible = ((e'.game m).run P t).toVisible := by
  intro e'
  have past (i : ℕ) (hi : i < t) :
      (e.game m).trace P i = (e'.game m).trace P i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have he : (fun j : Fin i => (e.game m).trace P j) =
          fun j : Fin i => (e'.game m).trace P j :=
        funext fun j => ih j j.isLt (j.isLt.trans hi)
      have hv : ((e.game m).run P i).toVisible = ((e'.game m).run P i).toVisible := by
        rw [AdaptiveInstance.run_visible, AdaptiveInstance.run_visible, he]
        rfl
      refine Prod.ext (congrArg Visible.reply hv) ?_
      rw [run_gradient, run_gradient, h i hi, show ((e.game m).run P i).play =
        ((e'.game m).run P i).play from congrArg Visible.play hv]
  rw [AdaptiveInstance.run_visible, AdaptiveInstance.run_visible,
    show (fun j : Fin t => (e.game m).trace P j) = fun j : Fin t => (e'.game m).trace P j from
      funext fun j => past j j.isLt]
  rfl

end Oblivious

theorem certifiedAE_iff :
    CertifiedAE μ A T D L ↔
      ∀ r : ℝ, 0 < r → ∀ e : Oblivious n T D L r, ∀ᵐ s ∂μ, ∀ t < T,
        ((e.game m).run (A.policy s) t).play ∈
          hull 0 (prefixReply ((e.game m).trace (A.policy s)) (t + 1)) := by
  have eq {r : ℝ} (hr : 0 < r) (e : Oblivious n T D L r) (s : S) (t : ℕ) :=
    prefix_certification (A.policy s) _ (t + 1) hr e.oracle
      ((e.game m).consistent (A.policy s) (t + 1))
  constructor
  · intro h r hr e
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t < T
    · filter_upwards [h r hr e t ht] with s hs _
      rw [← eq hr e s t]
      exact hs
    exact Filter.Eventually.of_forall fun _ h' => (ht h').elim
  · intro h r hr e t ht
    filter_upwards [h r hr e] with s hs
    have hh := hs t ht
    rw [← eq hr e s t] at hh
    exact hh

theorem CertifiedAE.feasible (cert : CertifiedAE μ A T D L) (hr : 0 < r)
    (e : Oblivious n T D L r) (t : ℕ) (ht : t < T) :
    ∀ᵐ s ∂μ, ((e.game m).run (A.policy s) t).play ∈ e.body.carrier := by
  filter_upwards [cert r hr e t ht] with s hs
  exact hs r hr e.body e.oracle ((e.game m).consistent (A.policy s) (t + 1))

theorem certifiedAE_of_certified
    (hc : ∀ᵐ s ∂μ, ∀ b : ℝ, 0 < b → (A.policy s).Certified 0 D b) :
    CertifiedAE μ A T D L := by
  intro r _ e t _
  filter_upwards [hc] with s hs b hb B F hF
  rw [AdaptiveInstance.play_position]
  exact hs b hb B F _ t hF

end Lemmata.RollingBallRegret.Unknown
