module

public import Lemmata.RollingBallRegret.Unknown.Feedback
public import Mathlib.Tactic

/-! Compile a measurable path recipe to a worker. For a queried level,
all ancestor data have been released, all ancestor replies are known,
and earlier calls at the same level are available in order. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Feedback
open Strategy Grid Calendar
variable {n T m : ℕ} {U : Units T m} {G : Grid U} {P : Plan G}
  (F : Feedback P n) {t : ℕ} {ω τ : Trace n m}

noncomputable def path (ht : 3 * P.calendar.N ≤ t) (ω : Trace n m) :=
  F.view ht ω (F.core ω)

theorem measurable_path (ht : 3 * P.calendar.N ≤ t) : Measurable (F.path ht) :=
  F.measurable_view ht F.measurable_core

theorem path_eq (ht : 3 * P.calendar.N ≤ t) (h : ∀ i < t, ω i = τ i) :
    F.path ht ω = F.path ht τ :=
  F.view_eq ht h (fun _ hi => F.causal (fun j hj => h j (hj.trans_lt hi)))

theorem visible (q : P.calendar.Task) (h : q.Agree ω τ) :
    Visible q.level q.number (F.path q.served ω) (F.path q.served τ) := by
  have before (j) (hj : j ≤ q.level) :
      2 * P.calendar.work j q.play ≤ q.time := by
    have hh := P.calendar.ancestor_data q.served hj q.number
    rwa [P.calendar.task_self] at hh
  have hg (j) (hj : j ≤ q.level) (r) (hr : r < 2 * P.calendar.work j q.play) :=
    F.grad_eq (h.1 r (hr.trans_le (before j hj)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [path, view, Plan.inputs, h.1 1 q.timing.1]
  · simp only [path, view, Plan.inputs, P.delayed_eq 0 rfl (hg 0 (Fin.zero_le _))]
  · intro j hj
    exact P.target_eq q.served j rfl (fun r hr =>
      F.causal (fun s hs => h.1 s (hs.trans_lt (hr.trans_le (before j hj))))) (hg j hj)
  · intro j hj
    funext l
    have hr := P.calendar.task_parent q.served hj l q.number
    rw [P.calendar.task_self] at hr
    exact q.read _ h hr
  · intro l hl
    have hr := P.calendar.task_order q.served q.level hl
    rw [P.calendar.task_self] at hr
    exact q.read _ h hr

noncomputable def worker : P.calendar.Worker n where
  initial := -F.rule.v₀
  query q ω := F.rule.ask q.level q.number (F.path q.served ω)
  play t ω := if ht : 3 * P.calendar.N ≤ t then (F.rule.output (F.path ht ω)).1 else 0
  measurable_query q := (F.rule.measurable_ask ..).comp (F.measurable_path q.served)
  measurable_play t := by
    split
    · exact (F.rule.measurable_output.comp (F.measurable_path _)).fst
    · exact measurable_const
  causal_query q _ _ h := F.rule.visible _ _ _ _ (F.visible q h)
  causal_play t _ _ h := by
    split
    · rename_i ht
      rw [F.path_eq ht h]
    · rfl

theorem query_eq (ht : 3 * P.calendar.N ≤ t) (i : Fin (G.d + 1)) (k : Fin (G.calls i))
    (ω : Trace n m) :
    F.worker.query (P.calendar.task ht i k) ω = F.rule.ask i k (F.path ht ω) :=
  P.shared_query F.rule F.b (F.core ω) (F.grad ω) ω ht i k

theorem reply_mem (ht : 3 * P.calendar.N ≤ t) (ω : Trace n m)
    (i : Fin (G.d + 1)) (k : Fin (G.calls i)) :
    (F.path ht ω).2.2.2 i k ∈ Set.range (prefixReply ω (t + 1)) := by
  let q := P.calendar.task ht i k
  have h : q.time < t := P.calendar.before_play ht i k
  exact ⟨(⟨q.time, by omega⟩, q.index),rfl⟩

theorem answers {a : Space n} {D : ℝ} {C : Body a D F.b} (O : Oracle C)
    (hr : ∀ q : P.calendar.Task, q.play < T → q.reply ω = O.answer (F.worker.query q ω))
    (ht : 3 * P.calendar.N ≤ t) (hT : t < T) (i : Fin (G.d + 1)) (k : Fin (G.calls i)) :
    (F.path ht ω).2.2.2 i k = O.answer (F.rule.ask i k (F.path ht ω)) := by
  rw [← F.query_eq]
  exact hr _ ((P.calendar.block_bounds i t).1.trans_lt hT)

/-- The actual post-feedback core satisfies the required equation with
the selected pair from that same path. -/
theorem update_eq (ht : 3 * P.calendar.N ≤ t) (ω : Trace n m) :
    F.core ω t = Core.update (fun i : Fin (G.d + 1) => 29 / (U.a * mass i))
      (fun i => Core.average (F.core ω) (P.calendar.L i) t) (F.grad ω t)
      (F.rule.face (F.path ht ω)).1 (F.rule.face (F.path ht ω)).2 := by
  conv_lhs => rw [F.core_eq, advance, dite_eq_left ht]
  rfl

end Lemmata.RollingBallRegret.Unknown.Feedback
