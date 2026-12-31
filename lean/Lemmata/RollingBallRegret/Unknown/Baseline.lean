module

public import Lemmata.RollingBallRegret.Unknown.Expectation
public import Lemmata.RollingBallRegret.PlanarLower
public import Mathlib.Tactic

/-! A planar distribution attaining the baseline at every radius, including
the ball endpoint. The same selector is used for every sign word. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Minimax
open scoped RealInnerProductSpace
variable {n T m : ℕ} {D L r : ℝ} {S : Type*} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

noncomputable def Loss.linear (g : Space n) : Loss n where
  value x := ⟪g, x⟫
  gradient _ := g
  measurable := measurable_const
  convex := ⟨convex_univ, fun x _ y _ a b _ _ _ => by
    simp [inner_add_right, real_inner_smul_right]⟩
  support x u := by simp [inner_sub_right]

noncomputable def linear (e : Instance n T D L r) : Oblivious n T D L r where
  body := e.body
  oracle := e.oracle
  measurable_oracle := e.measurable_oracle
  loss t := Loss.linear (e.gradient t)
  bounded t ht _ := e.norm_gradient t ht

theorem linear_game (e : Instance n T D L r) : (linear e).game m = e.adaptive m := rfl

theorem CertifiedAE.linear_feasible (cert : CertifiedAE μ A T D L) (hr : 0 < r) :
    A.Feasible μ T D L r := by
  intro e t ht
  have hf := cert.feasible hr (linear e) t ht
  rw [linear_game] at hf
  simpa only [e.embedded_play, linear] using hf

/-- An inscribed-ball bound implies a rolling-radius bound in positive
dimension. The reverse implication is unnecessary for the stadium. -/
theorem maximum_of_inballs {C : Body (0 : Space n) D r} (hn : 0 < n) (hr : 0 ≤ r)
    (bound : ∀ (v : Space n) (R : ℝ), 0 ≤ R →
      (∀ b : Space n, ‖b‖ ≤ R → v + b ∈ C.carrier) → R ≤ r) : MaximumRadius C := by
  intro R B he
  rcases le_total R 0 with h | h
  · exact h.trans hr
  obtain ⟨v, hv, _⟩ := B.exists_core_near B.oracle_nonempty.some hn h B.anchor_mem
  exact bound v R h fun b hb => he ▸ hv b hb

theorem linear_exact {e : Instance n T D L r} (hn : 0 < n) (hr : 0 ≤ r)
    (h : ExactGeometry e) : (linear e).Exact :=
  ⟨h.1, maximum_of_inballs hn hr h.2⟩

noncomputable def stadium (hd : 2 * r ≤ D) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (w : Signs.Word T) : Oblivious 2 T D L r :=
  linear (stadiumInstance hd hr hL w)

theorem stadium_exact (hd : 2 * r ≤ D) (hr : 0 ≤ r) (hL : 0 ≤ L) (w : Signs.Word T) :
    (stadium hd hr hL w).Exact :=
  linear_exact (by decide) hr ⟨(stadiumCore hd).diameter_exact hr (by linarith),
    (stadiumCore hd).radius_max hr⟩

theorem stadium_hard (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r) (hd : 2 * r ≤ D) :
    Hard (I := Signs.Word T) (stadium hd hr.le hL) m
      (baseline D L T / (2 * Real.sqrt 3)) := by
  apply hard_of_hull hr (stadium_exact hd hr.le hL)
  intro P _
  simp only [stadium, linear_game, Instance.embedded_regret, baseline, ← mul_assoc]
  exact stadium_average hd hr.le hL ht P

/-- The baseline term holds in dimension two with the stated constant.
The dimension and distribution are independent of the learner. -/
theorem baseline_lower (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r) (hd : 2 * r ≤ D) :
    LowerAt T m D L r 2 (baseline D L T / (2 * Real.sqrt 3)) :=
  ⟨2, by decide, le_rfl, Signs.Word T, inferInstance, inferInstance, _,
    stadium_hard m ht hL hr hd⟩

/-- For every learner, one fixed sign word already suffices. -/
theorem stadium_fixed {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {A : RandomStrategy S 2 m} (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r) (hd : 2 * r ≤ D)
    (cert : CertifiedAE μ A T D L) :
    ∃ w : Signs.Word T, baseline D L T / (2 * Real.sqrt 3) ≤
      (stadium hd hr.le hL w).expected μ A :=
  (stadium_hard m ht hL hr hd).fixed cert

end Lemmata.RollingBallRegret.Unknown
