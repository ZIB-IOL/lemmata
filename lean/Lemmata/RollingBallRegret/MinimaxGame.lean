module

public import Lemmata.RollingBallRegret.MinimaxStatement
public import Lemmata.RollingBallRegret.Geometric.Main
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic

/-! Measurability and integrability of realized regret, pure upper bounds,
and transfer of finite hard distributions to randomized learners. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace
variable {n m T : ℕ} {D L r : ℝ} {S : Type*} [MeasurableSpace S]

theorem RandomStrategy.measurable_slots (A : RandomStrategy S n m) (e : Instance n T D L r)
    (t : ℕ) {past : S → Fin t → Round (Space n) m} (hp : Measurable past) (j : Fin m) :
    Measurable (fun s => (A.policy s).slots e.oracle t (past s) j) := by
  conv => enter [1,s]; rw [Strategy.slots]
  split_ifs with h
  · exact measurable_const
  · exact e.measurable_oracle.comp ((A.query_joint t j).comp
      (measurable_id.prodMk (hp.prodMk (Measurable.of_eval fun i =>
        A.measurable_slots e t hp ⟨i.val,i.isLt.trans j.isLt⟩))))
termination_by j.val
decreasing_by exact i.isLt

theorem RandomStrategy.measurable_run (A : RandomStrategy S n m) (e : Instance n T D L r) (t : ℕ) :
    Measurable (fun s => (A.policy s).run e.oracle e.gradient t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    conv => enter [1,s]; rw [Strategy.run]
    have hp : Measurable (fun s : S => fun i : Fin t => (A.policy s).run e.oracle e.gradient i) :=
      Measurable.of_eval fun i => ih i i.isLt
    exact (Measurable.of_eval fun j => A.measurable_slots e t hp j).prodMk measurable_const

theorem RandomStrategy.measurable_position (A : RandomStrategy S n m) (e : Instance n T D L r)
    (t : ℕ) : Measurable (fun s => e.play (A.policy s) t) := by
  by_cases h : t = 0
  · simpa only [Instance.play,Strategy.position,h,ite_true] using
      (measurable_const : Measurable (fun _ : S => (0 : Space n)))
  · simp only [Instance.play,Strategy.position,ite_eq_right h]
    exact (A.play_joint t).comp (measurable_id.prodMk
      ((Measurable.of_eval fun i : Fin t => A.measurable_run e i).prodMk
        (measurable_fst.comp (A.measurable_run e t))))

theorem Instance.exists_best (e : Instance n T D L r) :
    ∃ u ∈ e.body.carrier, ∀ v ∈ e.body.carrier,
      ∀ (A : Strategy (Space n) m), e.loss A v ≤ e.loss A u := by
  let f (v : Space n) := ∑ t ∈ range T, ⟪e.gradient t,v⟫
  obtain ⟨u,hu,hm⟩ := e.body.compact.exists_isMinOn ⟨0,e.body.anchor_mem⟩
    (f := f) (by dsimp only [f]; fun_prop)
  refine ⟨u,hu,fun v hv A => ?_⟩
  have hh := isMinOn_iff.mp hm v hv
  simpa only [Instance.loss,inner_sub_right,sum_sub_distrib,sub_le_sub_iff_left,f] using
    (sub_le_sub_left hh (∑ t ∈ range T, ⟪e.gradient t,e.play A t⟫))

theorem Instance.regret_eq_best (e : Instance n T D L r) :
    ∃ u ∈ e.body.carrier, ∀ (A : Strategy (Space n) m), e.regret A = e.loss A u := by
  obtain ⟨u,hu,hm⟩ := e.exists_best (m := m)
  let : Nonempty e.body.carrier := ⟨⟨u,hu⟩⟩
  refine ⟨u,hu,fun A => le_antisymm (ciSup_le fun v => hm v v.property A) ?_⟩
  exact le_ciSup_of_le ⟨_,Set.forall_mem_range.mpr (fun v => hm v v.property A)⟩ ⟨u,hu⟩ le_rfl

theorem Instance.loss_le_regret (e : Instance n T D L r) (A : Strategy (Space n) m)
    {u : Space n} (hu : u ∈ e.body.carrier) : e.loss A u ≤ e.regret A := by
  obtain ⟨v,hv,hm⟩ := e.exists_best (m := m)
  exact le_ciSup_of_le ⟨_,Set.forall_mem_range.mpr (fun x => hm x x.property A)⟩ ⟨v,hv⟩ (hm u hu A)

theorem RandomStrategy.integrable_loss (A : RandomStrategy S n m) {μ : Measure S}
    [IsProbabilityMeasure μ] (feasible : A.Feasible μ T D L r) (e : Instance n T D L r)
    {u : Space n} (hu : u ∈ e.body.carrier) : Integrable (fun s => e.loss (A.policy s) u) μ := by
  unfold Instance.loss
  apply integrable_finsetSum
  intro t ht
  have f := A.measurable_position e t
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C := L*D) ?_⟩
  filter_upwards [feasible e t (mem_range.mp ht)] with s hs
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul (e.norm_gradient t (mem_range.mp ht))
    (e.body.diameter _ hs _ hu) (norm_nonneg _) ((norm_nonneg _).trans (e.norm_gradient t (mem_range.mp ht))))

theorem RandomStrategy.integrable_regret (A : RandomStrategy S n m) {μ : Measure S}
    [IsProbabilityMeasure μ] (feasible : A.Feasible μ T D L r) (e : Instance n T D L r) :
    Integrable (fun s => e.regret (A.policy s)) μ := by
  obtain ⟨u,hu,h⟩ := e.regret_eq_best (m := m)
  simp_rw [h]
  exact A.integrable_loss feasible e hu

/-- A deterministic certified strategy is an admissible randomized strategy
on the one-point probability space. -/
theorem achievable_upper (T m : ℕ) (hT : 0 < T) (hm : 0 < m) (D L r : ℝ)
    (hL : 0 < L) (hr : 0 < r) (hD : 2*r ≤ D) : Achievable T m D L r (72*rate D L r T m) := by
  intro n hn
  let A := Geometric.algorithm hn D L r T m
  have hc : A.Certified 0 D r := (Geometric.algorithm_spec hn 0 hL hr hD hT hm).1
  have hb : A.LinearBound 0 D L r T (72 * rate D L r T m) :=
    Geometric.linear_bound hn 0 hL hr hD hT hm
  let B : RandomStrategy Unit n m := {
    policy := fun _ => A
    query_joint := fun t j => (A.measurable_query t j).comp measurable_snd
    play_joint := fun t => (A.measurable_play t).comp measurable_snd }
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,B,?_,?_⟩
  · intro e t _
    exact Eventually.of_forall (fun _ => hc e.body e.oracle _ t (A.run_consistent e.oracle e.gradient (t+1)))
  · intro e
    have hg (t : ℕ) (ht : t < T) : ‖(A.run e.oracle e.gradient t).2‖ ≤ L :=
      (A.run_grad e.oracle e.gradient t) ▸ e.norm_gradient t ht
    let : Nonempty e.body.carrier := ⟨⟨0,e.body.anchor_mem⟩⟩
    have bound : e.regret A ≤ 72*rate D L r T m := by
      apply ciSup_le
      intro u
      simpa only [Instance.loss,Instance.play,Strategy.run_grad] using
        hb e.body e.oracle _ (A.run_consistent e.oracle e.gradient T) hg u.val u.property
    simpa [expected,B] using bound

/-- Finite hard instances may depend on the public problem parameters. Each
learner has an a.e. bound on the same average over instances. -/
theorem finite_hard_lower {I : Type*} [Fintype I] [Nonempty I] {c b : ℝ}
    (hn : 0 < n) (env : I → Instance n T D L r)
    (hard : ∀ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms) [IsProbabilityMeasure μ]
      (A : @RandomStrategy S ms n m), A.Feasible μ T D L r →
      ∀ᵐ s ∂μ, (Fintype.card I:ℝ)*c ≤ ∑ i, (env i).regret (A.policy s))
    (hb : Achievable T m D L r b) : c ≤ b := by
  obtain ⟨S,ms,μ,prob,A,hf,ha⟩ := hb n hn
  have hi := fun i => A.integrable_regret hf (env i)
  have he := integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
    (hard S ms μ A hf)
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  have upper := sum_le_sum (s := (univ : Finset I)) (fun i _ => ha (env i))
  simp only [sum_const,card_univ,nsmul_eq_mul] at upper
  exact le_of_mul_le_mul_left (he.trans upper) (by exact_mod_cast Fintype.card_pos (α := I))

end Lemmata.RollingBallRegret.Minimax
