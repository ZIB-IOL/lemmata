module

public import Lemmata.RollingBallRegret.Unknown.Calendar
public import Lemmata.RollingBallRegret.Unknown.Simulation
public import Mathlib.Tactic

/-! A job is named by its aligned play block. Its calls are routed to
finite transcript queries using the public calendar only. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Calendar
open Strategy
variable {n m d : ℕ} {a : Space n} {D b : ℝ} {C : Calendar d m}

/-- A single call, using the first play as the canonical job name. -/
structure Task (C : Calendar d m) where
  level : Fin d
  play : ℕ
  served : 3 * C.N ≤ play
  aligned : 2 * C.block level play = play
  number : Fin (C.calls level)

namespace Task
variable (q r : Task C)

noncomputable def slot := C.call q.served q.level q.number
noncomputable def time := round m q.slot
noncomputable def index := Calendar.index C.cap q.slot
noncomputable def reply (ω : Trace n m) := (ω q.time).1 q.index

theorem timing : 1 < q.time ∧ q.time % 2 = 1 ∧
    2 * C.work q.level q.play ≤ q.time ∧
    q.time < 2 * C.work q.level q.play + C.L q.level ∧ q.time < q.play :=
  C.timing q.served _ _

theorem unique (ht : q.time = r.time) (hi : q.index = r.index) : q = r := by
  have he : q.slot = r.slot := by
    rcases lt_trichotomy q.slot r.slot with h | h | h
    · rcases ordered C.cap h with h | h
      · exact (h.ne ht).elim
      · exact (h.2.ne hi).elim
    · exact h
    · rcases ordered C.cap h with h | h
      · exact (h.ne ht.symm).elim
      · exact (h.2.ne hi.symm).elim
  obtain ⟨hl, hb, hn⟩ := C.collision q.served r.served q.number r.number he
  have hp : q.play = r.play := by rw [← q.aligned, hb, r.aligned]
  cases q
  cases r
  simp only at hl hp hn
  subst_vars
  congr
  exact Fin.ext hn

/-- Equality of exactly the visible part of two full traces. -/
def Agree (ω τ : Trace n m) : Prop :=
  (∀ t < q.time, ω t = τ t) ∧ (∀ j < q.index, (ω q.time).1 j = (τ q.time).1 j)

theorem read {ω τ : Trace n m} (h : q.Agree ω τ) (hr : r.slot < q.slot) :
    r.reply ω = r.reply τ := by
  rcases ordered C.cap hr with he | ⟨he,hj⟩
  · rw [reply, reply, h.1 r.time he]
  · change r.time = q.time at he
    rw [reply, reply, he]
    exact h.2 _ hj

end Task

variable (C) {t : ℕ}

theorem block_served (ht : 3 * C.N ≤ t) (i : Fin d) : 3 * C.N ≤ 2 * C.block i t := by
  have h := C.before_block (dvd_mul_of_dvd_right (C.divides i) 3)
    (show 2 * (3 * C.top) ≤ t by unfold N at ht; omega)
  unfold N
  omega

theorem block_idem (i : Fin d) (t : ℕ) :
    C.block i (2 * C.block i t) = C.block i t := by
  exact le_antisymm (by have := (C.block_bounds i (2 * C.block i t)).1; omega)
    (C.before_block (C.block_dvd i t) le_rfl)

def task (ht : 3 * C.N ≤ t) (i : Fin d) (k : Fin (C.calls i)) : Task C :=
  ⟨i, 2 * C.block i t, C.block_served ht i, congrArg (2 * ·) (C.block_idem i t), k⟩

theorem task_slot (ht : 3 * C.N ≤ t) (i : Fin d) (k : Fin (C.calls i)) :
    (C.task ht i k).slot = C.call ht i k := by
  unfold Task.slot task
  dsimp only
  rw [C.shared _ ht (C.block_idem i t)]

theorem task_order (ht : 3 * C.N ≤ t) (i : Fin d) {k l : Fin (C.calls i)} (h : k < l) :
    (C.task ht i k).slot < (C.task ht i l).slot := by
  rw [task_slot,task_slot]
  exact (C.call ht i).strictMono h

theorem task_parent (ht : 3 * C.N ≤ t) {i j : Fin d} (h : i < j)
    (k : Fin (C.calls i)) (l : Fin (C.calls j)) :
    (C.task ht i k).slot < (C.task ht j l).slot := by
  rw [task_slot,task_slot]
  exact C.parent ht h k l

/-- The worker can use full traces for its formulas. Extensionality
ensures the arbitrary entries introduced by padding cannot affect them. -/
structure Worker (n : ℕ) where
  initial : Space n
  query : Task C → Trace n m → Space n
  play : ℕ → Trace n m → Space n
  measurable_query : ∀ q, Measurable (query q)
  measurable_play : ∀ t, Measurable (play t)
  causal_query : ∀ q ω τ, q.Agree ω τ → query q ω = query q τ
  causal_play : ∀ t ω τ, (∀ s < t, ω s = τ s) → play t ω = play t τ

namespace Worker
variable {C} (W : C.Worker n)

/-- Include earlier replies but no gradient from the current round. -/
def pad (t : ℕ) (j : Fin m) (x : (Fin t → Round (Space n) m) × (Fin j.val → Space n)) :
    Trace n m := fun s =>
  if h : s < t then x.1 ⟨s,h⟩ else
    (fun k => if h : k.val < j.val then x.2 ⟨k.val,h⟩ else 0, 0)

@[fun_prop] theorem measurable_pad (t : ℕ) (j : Fin m) : Measurable (pad (n := n) t j) := by
  apply Measurable.of_eval
  intro s
  unfold pad
  split
  · fun_prop
  apply Measurable.prodMk _ measurable_const
  apply Measurable.of_eval
  intro k
  split <;> fun_prop

open scoped Classical in
noncomputable def lookup (t : ℕ) (j : Fin m) (ω : Trace n m) : Space n :=
  if h : ∃ q : Task C, q.time = t ∧ q.index = j then W.query h.choose ω else 0

theorem lookup_eq (q : Task C) : W.lookup q.time q.index = W.query q := by
  funext ω
  have h : ∃ r : Task C, r.time = q.time ∧ r.index = q.index := ⟨q,rfl,rfl⟩
  rw [lookup, dite_eq_left h, Task.unique h.choose q h.choose_spec.1 h.choose_spec.2]

noncomputable def strategy (a : Space n) : Strategy (Space n) m where
  query t j x := if t % 2 = 0 then 0 else
    if t = 1 then (if j.val = 0 then W.initial else 0) else W.lookup t j (pad t j x)
  play t x := if t < 3 * C.N then a else W.play t (Testing.past t x.1)
  measurable_query t j := by
    split
    · exact measurable_const
    split
    · exact measurable_const
    unfold lookup
    split
    · exact (W.measurable_query _).comp (measurable_pad t j)
    · exact measurable_const
  measurable_play t := by
    split
    · exact measurable_const
    exact (W.measurable_play _).comp ((Testing.measurable_past _).comp measurable_fst)

theorem work_only (t : ℕ) (ht : t % 2 = 0) (j : Fin m) (x) :
    (W.strategy a).query t j x = 0 := by simp [strategy, ht]

theorem position (ω : Trace n m) (t : ℕ) :
    (W.strategy a).position a ω t = if t < 3 * C.N then a else W.play t ω := by
  have := C.top_pos
  by_cases h : t < 3 * C.N
  · simp [Strategy.position, strategy, h]
  have ht : t ≠ 0 := by unfold N at h; omega
  simp only [Strategy.position, strategy, ite_eq_right ht, ite_eq_right h]
  exact W.causal_play _ _ _ (Testing.past_eq ω t)

variable {B : Body a D b} {O : Oracle B} {ω : Trace n m} {T : ℕ}

theorem origin (hc : (W.strategy a).Consistent O ω T) (ht : 1 < T) :
    (ω 1).1 ⟨0,C.cap⟩ = O.answer W.initial := by
  simpa [strategy] using hc 1 ht ⟨0,C.cap⟩

/-- Each slot really returns the fixed selector's answer to the worker's
query. A job may span rounds, or use successive slots within one round. -/
theorem answer (hc : (W.strategy a).Consistent O ω T) (q : Task C) (ht : q.time < T) :
    q.reply ω = O.answer (W.query q ω) := by
  have h := hc q.time ht q.index
  have ht₁ := q.timing.1
  simp only [strategy, ite_eq_right (by omega : q.time ≠ 0), q.timing.2.1, one_ne_zero,
    ite_false, ite_eq_right (by omega : q.time ≠ 1), W.lookup_eq] at h
  refine h.trans (congrArg O.answer (W.causal_query _ _ _ ?_))
  constructor
  · intro s hs
    simp [pad, hs]
  · intro j hj
    simp [pad, hj]

theorem served_answer (hc : (W.strategy a).Consistent O ω T)
    (ht : 3 * C.N ≤ t) (hT : t < T) (i : Fin d) (k : Fin (C.calls i)) :
    (C.task ht i k).reply ω = O.answer (W.query (C.task ht i k) ω) :=
  W.answer hc _ ((C.task ht i k).timing.2.2.2.2.trans_le
    ((C.block_bounds i t).1.trans hT.le))

end Worker
end Lemmata.RollingBallRegret.Unknown.Calendar
