module

public import Lemmata.RollingBallRegret.Unknown.Dilation
public import Mathlib.Tactic

/-! Transporting a finite hard distribution. A learner in physical units
is simulated in normalized units on the same seed. No change to queries,
ties, the call budget or the feedback order is needed. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Minimax Strategy Finset
variable {n T m : ℕ} {D L r b d l : ℝ} {S : Type*} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

noncomputable def pullback (A : RandomStrategy S n m) (d l : ℝ) : RandomStrategy S n m where
  policy s := (A.policy s).rescale d⁻¹ l⁻¹
  query_joint t j := (A.query_joint t j).comp
    (f := fun x : S × ((Fin t → Round (Space n) m) × (Fin j.val → Space n)) => (x.1,
      (fun i => unitRound d⁻¹ l⁻¹ (x.2.1 i), fun k => (d⁻¹)⁻¹ • x.2.2 k))) (by fun_prop)
  play_joint t := (continuous_const_smul d⁻¹).measurable.comp
    ((A.play_joint t).comp
      (f := fun x : S × ((Fin t → Round (Space n) m) × (Fin m → Space n)) => (x.1,
      (fun i => unitRound d⁻¹ l⁻¹ (x.2.1 i), fun j => (d⁻¹)⁻¹ • x.2.2 j))) (by fun_prop))

theorem lift_consistent {P : Strategy (Space n) m} {C : Body (0 : Space n) D r}
    {O : Oracle C} {ω : Trace n m} {k : ℕ} (hd : 0 < d)
    (hc : (P.rescale d⁻¹ l⁻¹).Consistent O ω k) :
    P.Consistent (dilateOracle O hd) (unitRound d⁻¹ l⁻¹ ∘ ω) k := by
  intro t ht j
  have h := congrArg (d • ·) (hc t ht j)
  by_cases hz : t = 0 <;>
    simpa [Function.comp_apply, unitRound, dilateOracle, rescale, hz] using h

namespace Oblivious
variable (e : Oblivious n T D L r) (P : Strategy (Space n) m)
  (hd : 0 < d) (hl : 0 < l)

/-- Uniqueness for a closed interaction, including play-dependent feedback. -/
theorem trace_unique (ω : Trace n m) (hc : ∀ k, P.Consistent e.oracle ω k)
    (hg : ∀ t, (ω t).2 = (e.loss t).gradient (P.position 0 ω t)) :
    (e.game m).trace P = ω := by
  funext t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hp : (fun i : Fin t => (e.game m).trace P i) = fun i : Fin t => ω i :=
      funext fun i => ih i i.isLt
    have hq : ((e.game m).trace P t).1 = (ω t).1 := by
      funext j
      have he (i : ℕ) (hi : i < m) :
          ((e.game m).trace P t).1 ⟨i, hi⟩ = (ω t).1 ⟨i, hi⟩ := by
        induction i using Nat.strong_induction_on with
        | h i prev =>
          rw [(e.game m).consistent P (t + 1) t (Nat.lt_succ_self _),
            hc (t + 1) t (Nat.lt_succ_self _)]
          split_ifs
          · rfl
          exact congrArg e.oracle.answer (congrArg (P.query t _)
            (Prod.ext hp (funext fun s => prev s.val s.isLt (s.isLt.trans hi))))
      exact he j.val j.isLt
    have hx : ((e.game m).run P t).play = P.position 0 ω t := by
      rw [AdaptiveInstance.play_position]
      simp only [position, hq, hp]
    exact Prod.ext hq (by rw [e.run_gradient, hx, hg])

theorem scale_trace :
    ((e.scale hd hl).game m).trace P =
      unitRound d⁻¹ l⁻¹ ∘ (e.game m).trace (P.rescale d⁻¹ l⁻¹) := by
  apply trace_unique
  · intro k
    exact lift_consistent hd ((e.game m).consistent _ k)
  intro t
  change (l⁻¹)⁻¹ • ((e.game m).trace _ t).2 = l • (e.loss t).gradient
    (d⁻¹ • P.position 0 (unitRound d⁻¹ l⁻¹ ∘ _) t)
  rw [inv_inv, e.run_gradient, AdaptiveInstance.play_position, position_rescale]

theorem scale_play (t : ℕ) :
    ((e.game m).run (P.rescale d⁻¹ l⁻¹) t).play =
      d⁻¹ • (((e.scale hd hl).game m).run P t).play := by
  rw [AdaptiveInstance.play_position, position_rescale, AdaptiveInstance.play_position,
    e.scale_trace]

theorem scale_gap (u : Space n) :
    (e.scale hd hl).gap P (d • u) = d * l * e.gap (P.rescale d⁻¹ l⁻¹) u := by
  rw [gap, gap, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [e.scale_play P hd hl t, mul_sub]
  simp only [scale, Loss.scale, inv_smul_smul₀ hd.ne']

theorem scale_regret :
    ((e.scale hd hl).game m).regret P = d * l * (e.game m).regret (P.rescale d⁻¹ l⁻¹) := by
  obtain ⟨u, hu, h⟩ := e.best (m := m)
  obtain ⟨_, ⟨v, hv, rfl⟩, h'⟩ := (e.scale hd hl).best (m := m)
  rw [(h' P).1, (h _).1]
  apply le_antisymm
  · change (e.scale hd hl).gap P (d • v) ≤ _
    rw [scale_gap]
    exact mul_le_mul_of_nonneg_left ((h _).2 v hv) (mul_nonneg hd.le hl.le)
  · rw [← scale_gap e P hd hl u]
    exact (h' P).2 _ ((dilate_mem hd).mpr hu)

end Oblivious

theorem CertifiedAE.pullback (hd : 0 < d) (hl : 0 < l)
    (h : CertifiedAE μ A T (d * D) (l * L)) : CertifiedAE μ (pullback A d l) T D L := by
  intro r hr e t ht
  filter_upwards [h _ (mul_pos hd hr) (e.scale hd hl) t ht] with s hs b hb B F hc
  simp only [Unknown.pullback] at hc
  have hc' := lift_consistent (P := A.policy s) (l := l) hd hc
  rw [← e.scale_trace (A.policy s) hd hl] at hc'
  have hx := hs _ (mul_pos hd hb) _ (dilateOracle F hd) hc'
  change ((e.game m).run ((A.policy s).rescale d⁻¹ l⁻¹) t).play ∈ B.carrier
  rw [e.scale_play _ hd hl, ← dilate_mem hd, smul_inv_smul₀ hd.ne']
  exact hx

theorem LowerAt.scale {dim : ℕ} (h : LowerAt T m D L r dim b) (hd : 0 < d) (hl : 0 < l) :
    LowerAt T m (d * D) (l * L) (d * r) dim (d * l * b) := by
  obtain ⟨n, hn, hn', I, fi, ne, E, geom, hard⟩ := h
  refine ⟨n, hn, hn', I, fi, ne, fun i => (E i).scale hd hl, fun i => (geom i).scale hd hl, ?_⟩
  intro S ms μ prob A cert
  have avg := hard S ms μ (pullback A d l) (cert.pullback hd hl)
  simp only [Oblivious.expected, Oblivious.scale_regret, integral_const_mul, ← mul_sum]
  simp only [Oblivious.expected, pullback] at avg
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left avg (mul_nonneg hd.le hl.le)

end Lemmata.RollingBallRegret.Unknown
