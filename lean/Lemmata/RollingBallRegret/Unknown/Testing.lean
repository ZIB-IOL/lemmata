module

public import Lemmata.RollingBallRegret.Extension
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic

/-! A measurable regret test with restarts under the strict oracle cap.

Time is zero based. Work occupies odd indices. At a positive even index
the first query tests the preceding even-length phase prefix. A failed
test starts a new phase at the anchor on that very round. The phase
strategies never see the test answers in their own query slots. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown

open Finset Strategy
open scoped RealInnerProductSpace
variable {n m : ℕ}

/-- The family and initial budget are chosen using public information.
Every phase keeps the original horizon. -/
structure Testing (n m : ℕ) where
  anchor : Space n
  first : Fin m
  first_eq : first.val = 0
  phase : ℕ → Strategy (Space n) m
  initial : ℝ

namespace Testing
variable (W : Testing n m)

/-- The state consists of the phase number and its starting index. -/
abbrev State := ℕ × ℕ

noncomputable def budget (j : ℕ) : ℝ := 2 ^ j * W.initial

/-- Work rounds retain all their replies. All gradients, including those
observed during initialization, enter the test. -/
def localTrace (ω : Trace n m) (p : ℕ) : Trace n m := fun i =>
  (if i % 2 = 0 then fun _ => W.anchor else (ω (p + i)).1, (ω (p + i)).2)

noncomputable def regret (ω : Trace n m) (s : State) (t : ℕ) (u : Space n) : ℝ :=
  ∑ i ∈ range (t - s.2), ⟪(ω (s.2 + i)).2,
    (W.phase s.1).position W.anchor (W.localTrace ω s.2) i - u⟫

noncomputable def direction (ω : Trace n m) (s : State) (t : ℕ) : Space n :=
  ∑ i ∈ range (t - s.2), (ω (s.2 + i)).2

def testRound (t : ℕ) : Prop := t ≠ 0 ∧ t % 2 = 0
instance (t : ℕ) : Decidable (testRound t) := by unfold testRound; infer_instance

noncomputable def advance (ω : Trace n m) (s : State) (t : ℕ) (z : Space n) : State :=
  if testRound t ∧ W.budget s.1 < W.regret ω s t z then (s.1 + 1, t) else s

/-- State just before this round's queries. -/
noncomputable def state (ω : Trace n m) : ℕ → State
  | 0 => (0, 0)
  | t + 1 => W.advance ω (state ω t) t ((ω t).1 W.first)

/-- Extend a completed history with dummy rows, never used in a decision. -/
def past (t : ℕ) (x : Fin t → Round (Space n) m) : Trace n m :=
  fun i => if h : i < t then x ⟨i, h⟩ else 0

noncomputable def queryAt (ω : Trace n m) (s : State) (t : ℕ) (j : Fin m)
    (earlier : Fin j.val → Space n) : Space n :=
  if t % 2 = 0 then
    if t ≠ 0 ∧ j = W.first then direction ω s t else 0
  else (W.phase s.1).query (t - s.2) j (fun i => W.localTrace ω s.2 i, earlier)

noncomputable def playAt (ω : Trace n m) (s : State) (t : ℕ) (row : Fin m → Space n) : Space n :=
  if t - s.2 = 0 then W.anchor else
    (W.phase s.1).play (t - s.2) (fun i => W.localTrace ω s.2 i,
      if (t - s.2) % 2 = 0 then fun _ => W.anchor else row)

@[fun_prop] theorem measurable_localTrace (p : ℕ) :
    Measurable (fun ω => W.localTrace ω p) := by
  apply Measurable.of_eval
  intro i
  unfold localTrace
  split <;> fun_prop

@[fun_prop] theorem measurable_past (t : ℕ) :
    Measurable (past (n := n) (m := m) t) := by
  apply Measurable.of_eval
  intro i
  unfold past
  split <;> fun_prop

@[fun_prop] theorem measurable_localPosition (s : State) (i : ℕ) :
    Measurable (fun ω => (W.phase s.1).position W.anchor (W.localTrace ω s.2) i) := by
  unfold Strategy.position
  split
  · exact measurable_const
  · exact ((W.phase s.1).measurable_play _).comp (by fun_prop)

theorem measurable_regret {X : Type*} [MeasurableSpace X] (s : State) (t : ℕ)
    {ω : X → Trace n m} {z : X → Space n} (hω : Measurable ω) (hz : Measurable z) :
    Measurable (fun x => W.regret (ω x) s t (z x)) := by
  unfold regret
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.inner (by fun_prop)
    (((W.measurable_localPosition s i).comp hω).sub hz)

private theorem dispatch {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {s : X → State} (hs : Measurable s) (f : State → X → Y) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => f (s x) x) :=
  (measurable_from_prod_countable_right (f := fun z : State × X => f z.1 z.2) hf).comp
    (hs.prodMk measurable_id)

theorem measurable_advance {X : Type*} [MeasurableSpace X] (s : State) (t : ℕ)
    {ω : X → Trace n m} {z : X → Space n} (hω : Measurable ω) (hz : Measurable z) :
    Measurable (fun x => W.advance (ω x) s t (z x)) := by
  by_cases ht : testRound t
  · simp only [advance, ht, true_and]
    have h : Measurable (fun x => W.regret (ω x) s t (z x)) :=
      W.measurable_regret s t hω hz
    exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const measurable_const
  · simp only [advance, ht, false_and, ite_false]
    exact measurable_const

theorem measurable_state (t : ℕ) : Measurable (fun ω => W.state ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [state]
    exact dispatch ih (fun s ω => W.advance ω s t ((ω t).1 W.first))
      (fun s => W.measurable_advance s t measurable_id (by fun_prop))

/-- The wrapper has exactly the same per-round slot type as the worker.
In particular, one slot suffices for testing even when `m = 1`. -/
noncomputable def strategy : Strategy (Space n) m where
  query t j x := W.queryAt (past t x.1) (W.state (past t x.1) t) t j x.2
  play t x := W.playAt (past t x.1)
    (W.advance (past t x.1) (W.state (past t x.1) t) t (x.2 W.first)) t x.2
  measurable_query t j := by
    refine dispatch (X := (Fin t → Round (Space n) m) × (Fin j.val → Space n))
      ((W.measurable_state t).comp ((measurable_past t).comp measurable_fst))
      (fun s x => W.queryAt (past t x.1) s t j x.2) ?_
    intro s
    unfold queryAt
    split
    · split
      · unfold direction
        fun_prop
      · exact measurable_const
    · exact ((W.phase _).measurable_query _ _).comp (by fun_prop)
  measurable_play t := by
    have hm : Measurable (fun x : (Fin t → Round (Space n) m) × (Fin m → Space n) =>
        W.advance (past t x.1) (W.state (past t x.1) t) t (x.2 W.first)) := by
      exact dispatch (X := (Fin t → Round (Space n) m) × (Fin m → Space n))
        ((W.measurable_state t).comp ((measurable_past t).comp measurable_fst))
        (fun s x => W.advance (past t x.1) s t (x.2 W.first))
        (fun s => W.measurable_advance s t (by fun_prop) (by fun_prop))
    refine dispatch hm (fun s x => W.playAt (past t x.1) s t x.2) ?_
    intro s
    unfold playAt
    split
    · exact measurable_const
    · split <;> exact ((W.phase _).measurable_play _).comp (by fun_prop)

end Testing
end Lemmata.RollingBallRegret.Unknown
