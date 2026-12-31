module

public import Lemmata.RollingBallRegret.Unknown.Worker
public import Mathlib.Tactic

/-! A static view of the root-to-leaf path serving a play. One can
evaluate a list algorithm on these arrays without threading a scheduler
through it. Each query may see only the indicated part of the arrays. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Grid Refresh Core Strategy Finset
variable {n T m : ℕ} {U : Units T m} {G : Grid U}

/-- The initialization core, initial target, per-level targets and actual
replies. These are plain finite products with their product measurable spaces. -/
abbrev Inputs (G : Grid U) (n : ℕ) :=
  Space n × Space n × (Fin (G.d + 1) → Space n) ×
    ((i : Fin (G.d + 1)) → Fin (G.calls i) → Space n)

def Visible (i : Fin (G.d + 1)) (k : Fin (G.calls i)) (x y : Inputs G n) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (∀ j ≤ i, x.2.2.1 j = y.2.2.1 j) ∧
  (∀ j < i, x.2.2.2 j = y.2.2.2 j) ∧ (∀ l < k, x.2.2.2 i l = y.2.2.2 i l)

/-- Pure functions for one path, independent of the horizon's history.
The sign of ask is the actual minimization direction. The initial call
minimizes in direction -v₀. The output pair is actual first, virtual second. -/
structure Recipe (G : Grid U) (n : ℕ) where
  v₀ : Space n
  unit : ‖v₀‖ = 1
  ask : (i : Fin (G.d + 1)) → Fin (G.calls i) → Inputs G n → Space n
  face : Inputs G n → Space n × Space n
  output : Inputs G n → Space n × Space n
  measurable_ask : ∀ i k, Measurable (ask i k)
  measurable_face : Measurable face
  measurable_output : Measurable output
  visible : ∀ i k x y, Visible i k x y → ask i k x = ask i k y

namespace Calendar
variable {d : ℕ} (C : Calendar d m) {i j : Fin d} {t u : ℕ}

theorem ancestor_block (hij : i ≤ j) (t : ℕ) :
    C.block i (2 * C.block j t) = C.block i t := by
  apply le_antisymm
  · have hb := (C.block_bounds i (2 * C.block j t)).1
    exact C.before_block (C.block_dvd ..) (hb.trans (C.block_bounds j t).1)
  · have h := C.before_block ((C.chain _ _ hij).trans (C.block_dvd i t))
      (C.block_bounds i t).1
    exact C.before_block (C.block_dvd ..) (Nat.mul_le_mul_left 2 h)

theorem task_shared (ht : 3 * C.N ≤ t) (hu : 3 * C.N ≤ u) (h : C.block i t = C.block i u)
    (k : Fin (C.calls i)) : C.task ht i k = C.task hu i k := by
  unfold task
  congr 1
  rw [h]

theorem task_self (q : C.Task) : C.task q.served q.level q.number = q := by
  cases q with
  | mk i t ht h k =>
    unfold task
    dsimp only
    congr 1

theorem before_play (ht : 3 * C.N ≤ t) (i : Fin d) (k : Fin (C.calls i)) :
    (C.task ht i k).time < t :=
  (C.task ht i k).timing.2.2.2.2.trans_le (C.block_bounds i t).1

theorem released (ht : 3 * C.N ≤ t) (i : Fin d) (k : Fin (C.calls i)) :
    2 * C.work i t ≤ (C.task ht i k).time := by
  rw [Task.time, C.task_slot]
  exact (C.timing ht i k).2.2.1

theorem ancestor_data (ht : 3 * C.N ≤ t) (hij : i ≤ j) (k : Fin (C.calls j)) :
    2 * C.work i t ≤ (C.task ht j k).time := by
  have h := C.before_block ((C.chain _ _ hij).trans (C.block_dvd i t))
    (C.block_bounds i t).1
  have hle := Nat.le_of_dvd (C.pos i) (C.chain _ _ hij)
  apply le_trans _ (C.released ht j k)
  unfold work
  omega

end Calendar

namespace Plan
variable (P : Plan G) {t u : ℕ} {z z' g g' : ℕ → Space n}

noncomputable def targetAt (z g : ℕ → Space n) (i : Fin (G.d + 1)) (t : ℕ) :=
  blockTarget U.a (mass i) (smooth T) (average z (P.calendar.L i) t) (P.delayed g i t)

noncomputable def inputs (b : ℝ) (v₀ : Space n) (z g : ℕ → Space n) (ω : Trace n m)
    (ht : 3 * P.calendar.N ≤ t) : Inputs G n :=
  ((ω 1).1 ⟨0,U.hm⟩ - b • v₀,
   blockTarget U.a 2 (smooth T) 0 (P.delayed g 0 t),
   fun i => P.targetAt z g i t,
   fun i k => (P.calendar.task ht i k).reply ω)

theorem delayed_eq (i : Fin (G.d + 1)) (h : P.calendar.block i t = P.calendar.block i u)
    (hg : ∀ r < 2 * P.calendar.work i t, g r = g' r) :
    P.delayed g i t = P.delayed g' i u := by
  have hw : P.calendar.work i t = P.calendar.work i u := by rw [Calendar.work, Calendar.work, h]
  rw [delayed, delayed, ← hw]
  exact sum_congr rfl fun r hr => hg _ (mem_range.mp hr)

theorem average_eq (ht : 3 * P.calendar.N ≤ t) (i : Fin (G.d + 1))
    (h : P.calendar.block i t = P.calendar.block i u)
    (hz : ∀ r < 2 * P.calendar.work i t, z r = z' r) :
    average z (P.calendar.L i) t = average z' (P.calendar.L i) u := by
  have hd := (P.calendar.data ht i).1
  rw [P.calendar.block_rounds] at hd
  rw [average, average, P.calendar.block_rounds, P.calendar.block_rounds, ← h]
  unfold mean
  apply congrArg
  refine sum_congr rfl fun r hr => hz _ ?_
  rw [← hd]
  exact (mem_Ico.mp hr).2

theorem target_eq (ht : 3 * P.calendar.N ≤ t) (i : Fin (G.d + 1))
    (h : P.calendar.block i t = P.calendar.block i u)
    (hz : ∀ r < 2 * P.calendar.work i t, z r = z' r)
    (hg : ∀ r < 2 * P.calendar.work i t, g r = g' r) :
    P.targetAt z g i t = P.targetAt z' g' i u := by
  rw [targetAt, targetAt, P.average_eq ht i h hz, P.delayed_eq i h hg]

/-- Every query in a shared job computes the same value no matter which
of its plays was used to obtain the ancestor path. -/
theorem shared_query (R : Recipe G n) (b : ℝ) (z g : ℕ → Space n) (ω : Trace n m)
    (ht : 3 * P.calendar.N ≤ t) (i : Fin (G.d + 1)) (k : Fin (G.calls i)) :
    R.ask i k (P.inputs b R.v₀ z g ω (P.calendar.block_served ht i)) =
      R.ask i k (P.inputs b R.v₀ z g ω ht) := by
  apply R.visible
  have hb (j) (hj : j ≤ i) := P.calendar.ancestor_block hj t
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [inputs, delayed, Calendar.work, hb 0 (Fin.zero_le _)]
  · exact fun j hj => P.target_eq (P.calendar.block_served ht i) j (hb j hj)
      (fun _ _ => rfl) (fun _ _ => rfl)
  · intro j hj
    funext l
    exact congrArg (fun q : P.calendar.Task => q.reply ω)
      (P.calendar.task_shared (P.calendar.block_served ht i) ht (hb j hj.le) l)
  · intro l _
    exact congrArg (fun q : P.calendar.Task => q.reply ω)
      (P.calendar.task_shared (P.calendar.block_served ht i) ht (hb i le_rfl) l)

end Plan
end Lemmata.RollingBallRegret.Unknown
