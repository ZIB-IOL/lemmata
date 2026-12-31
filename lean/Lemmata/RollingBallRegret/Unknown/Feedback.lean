module

public import Lemmata.RollingBallRegret.Unknown.Inputs
public import Mathlib.Tactic

/-! Measurable reconstruction of the feedback sequence for a path recipe.
The halfspace is evaluated using replies before the play. Only the core
update itself sees the current gradient. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Grid Refresh Core Strategy Finset
open scoped RealInnerProductSpace
variable {n T m : ℕ} {U : Units T m} {G : Grid U} {P : Plan G}

theorem measurable_ball (B : ℝ) : Measurable (ball (n := n) B) := by
  have he : ball (n := n) B = fun x => (Real.sqrt (B ^ 2 + ‖x‖ ^ 2))⁻¹ • (-x) := by
    funext x
    rw [ball, target, norm_lifted]
    rfl
  rw [he]
  fun_prop

theorem measurable_average (L t : ℕ) :
    Measurable (fun z : ℕ → Space n => average z L t) := by
  unfold average mean
  fun_prop

structure Feedback (P : Plan G) (n : ℕ) where
  b : ℝ
  L : ℝ
  rule : Recipe G n

namespace Feedback
variable (F : Feedback P n) {t : ℕ} {ω τ : Trace n m} {z z' : ℕ → Space n}

noncomputable def grad (ω : Trace n m) := P.masked F.L (fun t => (ω t).2)

noncomputable def view (ht : 3 * P.calendar.N ≤ t) (ω : Trace n m) (z : ℕ → Space n) :=
  P.inputs F.b F.rule.v₀ z (F.grad ω) ω ht

noncomputable def advance (t : ℕ) (ω : Trace n m) (z : ℕ → Space n) :=
  if ht : 3 * P.calendar.N ≤ t then
    let h := F.rule.face (F.view ht ω z)
    update (fun i : Fin (G.d + 1) => 29 / (U.a * mass i))
      (fun i => average z (P.calendar.L i) t) (F.grad ω t) h.1 h.2
  else 0

def extend (t : ℕ) (z : ∀ i, i < t → Space n) (i : ℕ) :=
  if hi : i < t then z i hi else 0

noncomputable def core (ω : Trace n m) :=
  Nat.strongRec (motive := fun _ => Space n)
    (fun t z => F.advance t ω (extend t z))

theorem grad_eq (h : ω t = τ t) : F.grad ω t = F.grad τ t := by
  simp only [grad, Plan.masked, h]

theorem view_eq (ht : 3 * P.calendar.N ≤ t)
    (hω : ∀ i < t, ω i = τ i) (hz : ∀ i < t, z i = z' i) :
    F.view ht ω z = F.view ht τ z' := by
  have hh (i : Fin (G.d + 1)) := (P.calendar.data ht i).2.1
  have hg (i : Fin (G.d + 1)) (r : ℕ) (hr : r < 2 * P.calendar.work i t) :=
    F.grad_eq (hω r (hr.trans_le (hh i)))
  have ht' : 1 < t := by
    have := P.calendar.top_pos
    unfold Calendar.N at ht
    omega
  unfold view Plan.inputs
  rw [hω 1 ht', P.delayed_eq 0 rfl (hg 0)]
  congr 1
  congr 1
  apply Prod.ext
  · exact funext fun i => P.target_eq ht i rfl
      (fun r hr => hz r (hr.trans_le (hh i))) (hg i)
  · funext i k
    simp only [Calendar.Task.reply, hω _ (P.calendar.before_play ht i k)]

theorem advance_eq (hω : ∀ i ≤ t, ω i = τ i) (hz : ∀ i < t, z i = z' i) :
    F.advance t ω z = F.advance t τ z' := by
  unfold advance
  split
  · rename_i ht
    have he (i : Fin (G.d + 1)) := P.average_eq ht i (u := t) rfl
      (fun r hr => hz r (hr.trans_le (P.calendar.data ht i).2.1))
    simp only [F.view_eq ht (fun i hi => hω i hi.le) hz, he, F.grad_eq (hω t le_rfl)]
  · rfl

theorem core_rec (ω : Trace n m) (t : ℕ) :
    F.core ω t = F.advance t ω (extend t (fun i _ => F.core ω i)) := by
  unfold core
  rw [Nat.strongRec_eq]

theorem core_eq (ω : Trace n m) (t : ℕ) : F.core ω t = F.advance t ω (F.core ω) := by
  rw [F.core_rec]
  exact F.advance_eq (fun _ _ => rfl) (fun _ hi => dite_eq_left hi)

theorem early (ω : Trace n m) (ht : t < 3 * P.calendar.N) : F.core ω t = 0 := by
  rw [F.core_eq, advance, dite_eq_right (not_le.mpr ht)]

theorem causal (h : ∀ i ≤ t, ω i = τ i) : F.core ω t = F.core τ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [F.core_eq, F.core_eq τ]
    exact F.advance_eq h (fun i hi => ih i hi (fun j hj => h j (hj.trans hi.le)))

@[fun_prop] theorem measurable_grad : Measurable F.grad := by
  apply Measurable.of_eval
  intro t
  unfold grad Plan.masked
  split <;> fun_prop

theorem measurable_view (ht : 3 * P.calendar.N ≤ t) {Z : Trace n m → ℕ → Space n}
    (hZ : Measurable Z) : Measurable (fun ω => F.view ht ω (Z ω)) := by
  have hd (i : Fin (G.d + 1)) : Measurable (fun ω => P.delayed (F.grad ω) i t) := by
    unfold Plan.delayed
    fun_prop
  unfold view Plan.inputs
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · unfold blockTarget
    exact measurable_const.add (((measurable_ball (Plan.smooth T)).comp (hd 0)).const_smul (radius U.a 2))
  · apply Measurable.of_eval
    intro i
    exact ((measurable_average _ _).comp hZ).add
      (((measurable_ball (Plan.smooth T)).comp (hd i)).const_smul (radius U.a (mass i)))
  · unfold Calendar.Task.reply
    fun_prop

theorem measurable_advance (t : ℕ) {Z : Trace n m → ℕ → Space n} (hZ : Measurable Z) :
    Measurable (fun ω => F.advance t ω (Z ω)) := by
  unfold advance
  split
  · rename_i ht
    have hh := F.rule.measurable_face.comp (F.measurable_view ht hZ)
    let v := fun ω => (F.rule.face (F.view ht ω (Z ω))).1
    let c := fun ω => (F.rule.face (F.view ht ω (Z ω))).2
    have hv : Measurable v := hh.fst
    have hc : Measurable c := hh.snd
    let y := fun ω => center (fun i : Fin (G.d + 1) => 29 / (U.a * mass i))
      (fun i => average (Z ω) (P.calendar.L i) t) (F.grad ω t)
    have hy : Measurable y := by
      unfold y center average mean
      fun_prop
    change Measurable fun ω => y ω - max 0 ⟪v ω, y ω - c ω⟫ • v ω
    fun_prop
  · exact measurable_const

theorem measurable_core : Measurable F.core := by
  apply Measurable.of_eval
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    simp_rw [F.core_rec _ t]
    apply F.measurable_advance
    apply Measurable.of_eval
    intro i
    unfold extend
    split
    · exact ih _ (by assumption)
    · exact measurable_const

end Feedback
end Lemmata.RollingBallRegret.Unknown
