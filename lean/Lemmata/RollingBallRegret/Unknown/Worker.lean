module

public import Lemmata.RollingBallRegret.Unknown.Dispatch
public import Lemmata.RollingBallRegret.Unknown.Physical
public import Lemmata.RollingBallRegret.Unknown.Reduction
public import Mathlib.Tactic

/-! Interface between the list algorithm and the public phase guarantee. Scheduling,
testing, and the conversion from local estimates to the public rate are
all outside this interface. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Strategy Finset
open scoped RealInnerProductSpace
variable {n m T : ℕ} {a : Space n} {D L b : ℝ} {U : Units T m} {G : Grid U}

namespace Plan
variable (P : Plan G)

/-- A sufficient worker contract. Only jobs serving a play before T need
to be simulated for the valid-guess estimate. The hull condition also
covers arbitrary traces, without a valid-guess assumption. -/
def HasWorker (a : Space n) (D L b : ℝ) : Prop :=
  ∃ W : P.calendar.Worker n,
    (∀ t ≥ 3 * P.calendar.N, ∀ ω : Trace n m,
      W.play t ω ∈ hull a (prefixReply ω (t + 1))) ∧
    ∀ (C : Body a D b) (O : Oracle C) (ω : Trace n m),
      (ω 1).1 ⟨0,U.hm⟩ = O.answer W.initial →
      (∀ q : P.calendar.Task, q.play < T → q.reply ω = O.answer (W.query q ω)) →
      (∀ t < T, ‖(ω t).2‖ ≤ L) →
      Nonempty (P.Run C L (fun t => if t < 3 * P.calendar.N then a else W.play t ω)
        (fun i => (ω i).2) (fun t => Set.range (prefixReply ω (t + 1))))

theorem worker_strategy (hn : 0 < n) (f : Fits U D b) (hL : 0 < L)
    (ht : 3 * P.calendar.N < T) (h : P.HasWorker a D L b) :
    ∃ A : Strategy (Space n) m, (∀ i, i % 2 = 0 → ∀ j x, A.query i j x = 0) ∧
      (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      A.LinearBound a D L b T (4000000000 * rate D L T m b) := by
  obtain ⟨W,hh,hr⟩ := h
  refine ⟨W.strategy a, W.work_only, (certified_iff_hull _ a D).mpr ?_, ?_⟩
  · intro r _ C O ω t _
    rw [W.position]
    split
    · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · exact hh _ (by omega) ω
  · intro C O ω hc hg u hu
    have hn' := P.calendar.top_pos
    have ht' : 1 < T := by unfold Calendar.N at ht; omega
    obtain ⟨R⟩ := hr C O ω (W.origin hc ht')
      (fun q hq => W.answer hc q (q.timing.2.2.2.2.trans hq)) hg
    simp_rw [W.position]
    exact P.physical hn O f hL hg R hu

end Plan

theorem short_phase (P : Plan G) (f : Fits U D b) (hL : 0 < L)
    (ht : T ≤ 3 * P.calendar.N) :
    (Strategy.anchor a m).LinearBound a D L b T (4000000000 * rate D L T m b) := by
  intro C _ ω _ hg u hu
  have ha := P.anchor_cost (x := (Strategy.anchor a m).position a ω)
    (g := fun t => (ω t).2) hu f hL hg (fun _ _ _ => Strategy.position_anchor ..)
  rw [min_eq_right ht] at ha
  have hD : 0 ≤ D := by linarith [f.width, f.nonneg]
  have h₀ : 0 ≤ baseline D L T := by unfold baseline; positivity
  exact ha.trans (by linarith [baseline_le hL U.ht U.hm f.nonneg (show 2*b ≤ D by linarith [f.width])])

end Lemmata.RollingBallRegret.Unknown
