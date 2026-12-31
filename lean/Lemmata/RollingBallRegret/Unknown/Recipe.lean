module

public import Lemmata.RollingBallRegret.Unknown.Compile
public import Mathlib.Tactic

/-! Reduction to an isolated path. The recipe never needs a clock,
a trace, a gradient history, or knowledge of the body. The latter are
used only in the proof of its local properties. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Grid Strategy Core Finset
open scoped RealInnerProductSpace
variable {n m T : ℕ} {a : Space n} {D b L : ℝ} {U : Units T m} {G : Grid U}
  {P : Plan G}

namespace Recipe
variable (R : Recipe G n)

/-- Feasibility on arbitrary input arrays, followed by local properties
on a single path whose entries are fixed-selector replies. No relation
between paths on different plays is required. -/
structure Correct (P : Plan G) (a : Space n) (D b : ℝ) : Prop where
  safe : ∀ (X : Inputs G n) (S : Set (Space n)),
    (∀ i k, X.2.2.2 i k ∈ S) → (R.output X).1 ∈ convexHull ℝ S
  valid : ∀ (C : Body a D b) (O : Oracle C) (X : Inputs G n)
    (z g : ℕ → Space n) (t : ℕ), 3 * P.calendar.N ≤ t →
    (∀ i ≤ t, ‖g i‖ ≤ 1) →
    X.1 = O.answer (-R.v₀) - b • R.v₀ →
    X.2.1 = Refresh.blockTarget U.a 2 (Plan.smooth T) 0 (P.delayed g 0 t) →
    (∀ i, X.2.2.1 i = P.targetAt z g i t) →
    (∀ i k, X.2.2.2 i k = O.answer (R.ask i k X)) →
    let v := (R.face X).1
    let c := (R.face X).2
    ‖v‖ = 1 ∧ (∀ k ∈ C.core, ⟪v,localPoint D b X.1 k - c⟫ ≤ 0) ∧
    (⟪v,z t - c⟫ ≤ 0 → P.Path z g t (R.output X).2) ∧
    ∀ S : Set (Space n), (∀ i k, X.2.2.2 i k ∈ S) → R.output X ∈ coupled S D b U.a X.1

end Recipe

namespace Feedback
variable (F : Feedback P n)

/-- For every trace, even if the radius is wrong, no output ever uses a
point outside the observed hull. -/
theorem safe (h : F.rule.Correct P a D F.b) (t : ℕ) (ht : 3 * P.calendar.N ≤ t)
    (ω : Trace n m) : F.worker.play t ω ∈ hull a (prefixReply ω (t + 1)) := by
  simp only [worker, dite_eq_left ht]
  exact h.safe (F.path ht ω) _ (fun i k => Set.mem_insert_of_mem _ (F.reply_mem ht ω i k))

theorem simulate (h : F.rule.Correct P a D F.b) (f : Fits U D F.b) (hL : 0 < F.L)
    (C : Body a D F.b) (O : Oracle C) (ω : Trace n m)
    (ho : (ω 1).1 ⟨0,U.hm⟩ = O.answer F.worker.initial)
    (hr : ∀ q : P.calendar.Task, q.play < T → q.reply ω = O.answer (F.worker.query q ω))
    (hg : ∀ t < T, ‖(ω t).2‖ ≤ F.L) :
    Nonempty (P.Run C F.L (fun t => if t < 3 * P.calendar.N then a else F.worker.play t ω)
      (fun i => (ω i).2) (fun t => Set.range (prefixReply ω (t + 1)))) := by
  let o := (ω 1).1 ⟨0,U.hm⟩ - F.b • F.rule.v₀
  have hc : o ∈ C.core := by
    have hh := (O.core_reply C f.nonneg (q := -F.rule.v₀) (by simp [F.rule.unit])).1
    rw [smul_neg, ← sub_eq_add_neg] at hh
    unfold o
    rw [ho]
    exact hh
  let pair := fun t => if ht : 3 * P.calendar.N ≤ t then F.rule.face (F.path ht ω) else 0
  let Y := fun t => if ht : 3 * P.calendar.N ≤ t then (F.rule.output (F.path ht ω)).2 else 0
  have check (t : ℕ) (ht : t ∈ Ico (3 * P.calendar.N) T) :=
    h.valid C O (F.path (mem_Ico.mp ht).1 ω) (F.core ω) (F.grad ω) t (mem_Ico.mp ht).1
      (fun i hi => P.masked_norm (g := fun r => (ω r).2) hL hg i (hi.trans_lt (mem_Ico.mp ht).2))
      (congrArg (fun x => x - F.b • F.rule.v₀) ho) rfl (fun _ => rfl)
      (F.answers O hr (mem_Ico.mp ht).1 (mem_Ico.mp ht).2)
  have he (t : ℕ) (ht : 3 * P.calendar.N ≤ t) :
      pair t = F.rule.face (F.path ht ω) := dite_eq_left ht
  refine ⟨⟨o,hc,F.core ω,fun t => (pair t).1,fun t => (pair t).2,Y,
    (fun _ ht _ => ite_eq_left ht), (fun _ hi => F.early ω hi), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [he t (mem_Ico.mp ht).1]
    exact (check t ht).1
  · intro t ht
    rw [he t (mem_Ico.mp ht).1]
    exact (check t ht).2.1
  · intro t ht
    rw [he t (mem_Ico.mp ht).1]
    exact F.update_eq (mem_Ico.mp ht).1 ω
  · intro t ht
    have ht' := (mem_Ico.mp ht).1
    rw [show Y t = _ from dite_eq_left ht']
    apply (check t ht).2.2.1
    rw [F.update_eq ht']
    exact update_feasible (check t ht).1
  · intro t ht
    have ht' := (mem_Ico.mp ht).1
    simp only [worker, Y, ite_eq_right (not_lt.mpr ht'), dite_eq_left ht']
    exact (check t ht).2.2.2 _ (F.reply_mem ht' ω)

end Feedback

theorem Recipe.hasWorker {R : Recipe G n} (f : Fits U D b) (hL : 0 < L)
    (h : R.Correct P a D b) : P.HasWorker a D L b := by
  let F : Feedback P n := ⟨b,L,R⟩
  exact ⟨F.worker, F.safe h, F.simulate h f hL⟩

end Lemmata.RollingBallRegret.Unknown
