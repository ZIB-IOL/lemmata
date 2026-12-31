module

public import Lemmata.RollingBallRegret.AdaptiveMinimaxStatement
public import Lemmata.RollingBallRegret.OracleLower
public import Mathlib.Tactic

/-! Realized adaptive runs obey the body-oracle protocol. Embedding the
oblivious linear instances transfers the quantitative lower bound to the
same adaptive convex game as the deterministic upper bound. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace
variable {n m T : ℕ} {D L r : ℝ}

namespace AdaptiveInstance
variable {a : Space n} (e : AdaptiveInstance n m T D L r a) (A : Strategy (Space n) m)

theorem run_visible (t : ℕ) :
    (e.run A t).toVisible = e.visible A t (fun i => e.trace A i.val) := by
  conv_lhs => rw [run]
  rfl

theorem run_feedback (t : ℕ) :
    (e.run A t).toFeedback = e.respond t (fun i => e.run A i.val) (e.run A t).toVisible := by
  conv_lhs => rw [run]
  rw [e.run_visible]
  rfl

theorem replies (t : ℕ) : (e.run A t).reply = A.slots e.oracle t (fun i => e.trace A i.val) :=
  congrArg Visible.reply (e.run_visible A t)

theorem consistent (k : ℕ) : A.Consistent e.oracle (e.trace A) k := by
  intro t ht j
  change (e.run A t).reply j = _
  rw [e.replies,Strategy.slots]
  split_ifs with h
  · rfl
  · congr 2
    exact Prod.ext rfl (funext fun s => (congrFun (e.replies A t) _).symm)

theorem play_position (t : ℕ) : (e.run A t).play = A.position a (e.trace A) t := by
  have eq := congrArg Visible.play (e.run_visible A t)
  change _ = (if t=0 then a else A.play t (_,A.slots e.oracle t _)) at eq
  rw [← e.replies] at eq
  exact eq

theorem feasible (cert : A.Certified a D r) (t : ℕ) : (e.run A t).play ∈ e.body.carrier := by
  rw [e.play_position]
  exact cert e.body e.oracle _ t (e.consistent A (t+1))

theorem regret_bound {b : ℝ} (cert : A.Certified a D r) (guar : A.Guarantees a D L r T b) :
    e.regret A ≤ b := by
  have good (t : ℕ) (ht : t<T) := e.valid t ht (fun i => e.run A i.val) (e.run A t).toVisible (e.feasible A cert t)
  simp_rw [← e.run_feedback] at good
  let f (t : ℕ) := (e.run A t).loss
  have sub (t : ℕ) (ht : t<T) (u : Space n) (hu : u ∈ e.body.carrier) :
      f t (A.position a (e.trace A) t)-f t u ≤ ⟪(e.trace A t).2,A.position a (e.trace A) t-u⟫ := by
    rw [← e.play_position]
    exact (good t ht).2.2 u hu
  have bound := A.regret_le guar e.body e.oracle _ (e.consistent A T) f
    (fun t ht => (good t ht).1) (fun t ht => (good t ht).2.1) sub
  simpa only [regret,f,e.play_position] using bound

end AdaptiveInstance

theorem upperExpectationLE_iff {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ} {b : ℝ} (hf : Integrable f μ) :
    UpperExpectationLE μ f b ↔ (∫ s, f s ∂μ) ≤ b := by
  constructor
  · intro h
    by_contra! gt
    obtain ⟨g,hg,major,small⟩ := h (((∫ s, f s ∂μ)-b)/2) (by linarith)
    linarith [integral_mono_ae hf hg major]
  · intro h ε he
    exact ⟨f,hf,Eventually.of_forall (fun _ => le_rfl),by linarith⟩

namespace Instance
variable (e : Instance n T D L r)

noncomputable def adaptive (m : ℕ) : AdaptiveInstance n m T D L r where
  body := e.body
  oracle := e.oracle
  respond t _ _ := ⟨fun u => ⟪e.gradient t,u⟫,e.gradient t⟩
  valid t ht _ x _ := ⟨⟨e.body.convex,fun a _ b _ c d _ _ _ => by
    simp [inner_add_right,real_inner_smul_right]⟩,e.norm_gradient t ht,fun u _ => by simp [inner_sub_right]⟩

theorem embedded_grad (A : Strategy (Space n) m) (t : ℕ) :
    ((e.adaptive m).trace A t).2 = e.gradient t :=
  congrArg Feedback.gradient ((e.adaptive m).run_feedback A t)

theorem embedded_trace (A : Strategy (Space n) m) :
    (e.adaptive m).trace A = A.run e.oracle e.gradient := by
  funext t
  exact (A.run_prefix e.oracle _ ((e.adaptive m).consistent A (t+1)) _
    (fun j _ => (e.embedded_grad A j).symm) t (Nat.lt_succ_self t)).symm

theorem embedded_play (A : Strategy (Space n) m) (t : ℕ) :
    ((e.adaptive m).run A t).play = e.play A t := by
  rw [AdaptiveInstance.play_position,e.embedded_trace]; rfl

theorem embedded_regret (A : Strategy (Space n) m) : (e.adaptive m).regret A = e.regret A := by
  have hl (t : ℕ) : ((e.adaptive m).run A t).loss = (fun u => ⟪e.gradient t,u⟫) :=
    congrArg Feedback.loss ((e.adaptive m).run_feedback A t)
  change (⨆ u : e.body.carrier, ∑ t ∈ range T, (_-_)) = _
  simp_rw [hl,e.embedded_play,← inner_sub_right]
  rfl

end Instance

theorem AdaptiveAchievable.linear {b : ℝ} (ach : AdaptiveAchievable T m D L r b) :
    Achievable T m D L r b := by
  intro n hn
  obtain ⟨S,ms,μ,prob,A,h⟩ := ach n hn
  have hf : A.Feasible μ T D L r := by
    intro e t ht
    filter_upwards [(h (e.adaptive m)).1 t ht] with s hs
    change ((e.adaptive m).run (A.policy s) t).play ∈ e.body.carrier at hs
    rwa [e.embedded_play] at hs
  refine ⟨S,ms,μ,prob,A,hf,fun e => ?_⟩
  have ub := (h (e.adaptive m)).2
  simp_rw [e.embedded_regret] at ub
  exact (upperExpectationLE_iff (A.integrable_regret hf e)).mp ub

theorem adaptive_achievable_upper (hT : 0 < T) (hm : 0 < m) (hL : 0 < L) (hr : 0 < r)
    (hd : 2*r ≤ D) : AdaptiveAchievable T m D L r (72*rate D L r T m) := by
  intro n hn
  obtain ⟨A,cert,guar⟩ := geometric_bound n hn 0 D L r hL hr hd T m hT hm
  let B : RandomStrategy Unit n m := {
    policy := fun _ => A
    query_joint := fun t j => (A.measurable_query t j).comp measurable_snd
    play_joint := fun t => (A.measurable_play t).comp measurable_snd }
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,B,fun e => ⟨?_,?_⟩⟩
  · exact fun t _ => Eventually.of_forall (fun _ => e.feasible A cert t)
  · intro ε he
    refine ⟨fun _ => e.regret A,integrable_const _,Eventually.of_forall (fun _ => le_rfl),?_⟩
    simpa using (e.regret_bound A cert guar).trans (le_add_of_nonneg_right he.le)

theorem adaptive_two_sided_minimax : AdaptiveTwoSidedMinimax := by
  obtain ⟨c,hc,linear⟩ := two_sided_minimax
  refine ⟨c,hc,fun T m hT hm D L r hL hr hd => ?_⟩
  let U := 72*rate D L r T m
  have upper : AdaptiveAchievable T m D L r U := adaptive_achievable_upper hT hm hL hr hd
  have low {x : ℝ} (hx : AdaptiveAchievable T m D L r x) : value T m D L r ≤ x :=
    csInf_le ⟨_,fun b hb => planar_lower hd hr.le hL.le hT hb⟩ hx.linear
  exact ⟨(linear T m hT hm D L r hL hr hd).1,le_csInf ⟨U,upper⟩ (fun _ h => low h),
    csInf_le ⟨_,fun _ h => low h⟩ upper⟩

end Lemmata.RollingBallRegret.Minimax
