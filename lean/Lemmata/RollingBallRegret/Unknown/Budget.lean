module

public import Lemmata.RollingBallRegret.Unknown.Simulation
public import Mathlib.Tactic

/-! The tested budget can overshoot the true guarantee by at most one doubling.
All other phases need only be feasible. No extra gradient is used to test a prefix. -/

@[expose] public section
namespace Lemmata.RollingBallRegret
open Finset Strategy
open scoped RealInnerProductSpace
variable {n m T t : ℕ} {a : Space n} {D L r U : ℝ}

/-- Complete the same strategy to its original horizon with zero gradients.
The fixed selector and the entire realized prefix are preserved. -/
theorem Strategy.LinearBound.prefix {A : Strategy (Space n) m}
    (h : A.LinearBound a D L r T U) (hL : 0 ≤ L) (ht : t ≤ T) :
    A.LinearBound a D L r t U := by
  intro C O ω hc hg u hu
  let g (i : ℕ) := if i < t then (ω i).2 else 0
  let τ := A.run O g
  have he := A.run_prefix O ω hc g (fun i hi => ite_eq_left hi)
  have hn : ∀ i < T, ‖(τ i).2‖ ≤ L := by
    intro i _
    change ‖(A.run O g i).2‖ ≤ L
    rw [A.run_grad]
    by_cases hi : i < t
    · simpa [g, hi] using hg i hi
    · simpa [g, hi] using hL
  let loss (i : ℕ) := ⟪(τ i).2, A.position a τ i - u⟫
  calc
    _ = ∑ i ∈ range t, loss i := by
      refine sum_congr rfl fun i hi => ?_
      have hit := mem_range.mp hi
      dsimp only [loss, τ]
      rw [he i hit, A.position_prefix (fun j hj => he j (hj.trans_lt hit))]
    _ = ∑ i ∈ range T, loss i := by
      refine sum_subset (range_mono ht) fun i _ hi => ?_
      simp [loss, τ, A.run_grad, g, show ¬i < t by simpa using hi]
    _ ≤ U := h C O τ (A.run_consistent O g T) hn u hu

namespace Unknown.Testing
variable (W : Testing n m) {C : Body W.anchor D r} (O : Oracle C) {ω : Trace n m}

theorem budget_succ (j : ℕ) : W.budget (j + 1) = 2 * W.budget j := by
  unfold budget
  ring

theorem initial_le (hi : 0 ≤ W.initial) (j : ℕ) : W.initial ≤ W.budget j := by
  induction j with
  | zero => simp [budget]
  | succ j ih => rw [budget_succ]; linarith

/-- The selected minimizer attains the largest regret over the whole body. -/
theorem test_max (ht : testRound t) (hc : W.strategy.Consistent O ω (t + 1)) :
    (ω t).1 W.first ∈ C.carrier ∧
    ∀ u ∈ C.carrier, W.regret ω (W.state ω t) t u ≤
      W.regret ω (W.state ω t) t ((ω t).1 W.first) := by
  rw [W.test_answer O ht hc]
  refine ⟨O.feasible _, fun u hu => ?_⟩
  have h := O.minimizes (direction ω (W.state ω t) t) u hu
  simp only [direction, sum_inner] at h
  simp only [regret, inner_sub_right, sum_sub_distrib]
  exact sub_le_sub_left h _

/-- Once a phase's full-horizon guarantee is within budget it cannot fail,
even if the actual run stops at an earlier test. -/
theorem valid_test (hw : W.WorkOnly) (hL : 0 ≤ L) (ht : testRound t) (htT : t ≤ T)
    (hc : W.strategy.Consistent O ω (t + 1)) (hg : ∀ i < t, ‖(ω i).2‖ ≤ L)
    (hs : (W.phase (W.state ω t).1).LinearBound W.anchor D L r T
      (W.budget (W.state ω t).1)) :
    W.regret ω (W.state ω t) t ((ω t).1 W.first) ≤ W.budget (W.state ω t).1 := by
  have hpre : W.strategy.Consistent O ω t := fun i hi => hc i (by omega)
  have h := hs.prefix hL (show t - (W.state ω t).2 ≤ T by omega)
  exact h C O _ (W.local_consistent O hw t hpre)
    (fun i hi => hg ((W.state ω t).2 + i) (by omega)) _ (W.test_max O ht hc).1

/-- It suffices to prove a phase bound for budgets covering a threshold `U`.
The actual strategy has no access to that threshold. -/
theorem budget_ceiling (hw : W.WorkOnly) (hL : 0 ≤ L)
    (hsafe : ∀ j, U ≤ W.budget j → (W.phase j).LinearBound W.anchor D L r T (W.budget j))
    (htT : t ≤ T) (hc : W.strategy.Consistent O ω t) (hg : ∀ i < t, ‖(ω i).2‖ ≤ L) :
    W.budget (W.state ω t).1 ≤ max W.initial (2 * U) := by
  induction t with
  | zero => simp [budget, state]
  | succ t ih =>
    rw [state, advance]
    split
    · rename_i h
      have hlt : W.budget (W.state ω t).1 < U := by
        by_contra! hge
        exact h.2.not_ge (W.valid_test O hw hL h.1 (by omega : t ≤ T) hc
          (fun i hi => hg i (by omega)) (hsafe _ hge))
      exact le_trans (by rw [budget_succ]; linarith : W.budget ((W.state ω t).1 + 1) ≤ 2 * U)
        (le_max_right ..)
    · exact ih (by omega) (fun i hi => hc i (by omega)) (fun i hi => hg i (by omega))

noncomputable def loss (ω : Trace n m) (t : ℕ) (u : Space n) : ℝ :=
  ⟪(ω t).2, W.strategy.position W.anchor ω t - u⟫

theorem regret_succ (ω : Trace n m) (t : ℕ) (u : Space n) :
    W.regret ω (W.state ω (t + 1)) (t + 1) u =
      W.regret ω (W.state ω (t + 1)) t u + W.loss ω t u := by
  have hp : (W.state ω (t + 1)).2 ≤ t := by
    have hb := W.state_bounds ω t
    rw [state, advance]
    split <;> simp [hb.1]
  unfold regret loss
  rw [show t + 1 - (W.state ω (t + 1)).2 = t - (W.state ω (t + 1)).2 + 1 by omega,
    sum_range_succ, Nat.add_sub_of_le hp, W.play_eq ω t _ rfl]

/-- At odd indices one round has not yet been tested. At even indices the
pending suffix has length at most two, also when the horizon ends there. -/
theorem phase_cost (hL : 0 ≤ L) (hi : 0 ≤ W.initial)
    (hcert : W.strategy.Certified W.anchor D r)
    (hc : W.strategy.Consistent O ω t) (hg : ∀ i < t, ‖(ω i).2‖ ≤ L)
    {u : Space n} (hu : u ∈ C.carrier) :
    W.regret ω (W.state ω t) t u ≤ W.budget (W.state ω t).1 +
      (if t % 2 = 0 then 2 else 1) * (L * D) := by
  have hd : 0 ≤ D := by simpa using C.diameter u hu u hu
  have hld := mul_nonneg hL hd
  induction t with
  | zero => simp [regret, state, budget]; linarith
  | succ t ih =>
    have hl : W.loss ω t u ≤ L * D :=
      (real_inner_le_norm ..).trans (mul_le_mul (hg t (by omega))
        (C.diameter _ (hcert C O ω t hc) _ hu) (norm_nonneg _) hL)
    have hprev := ih (fun i hi => hc i (by omega)) (fun i hi => hg i (by omega))
    rw [regret_succ, state, advance]
    split
    · have hpos := hi.trans (W.initial_le hi ((W.state ω t).1 + 1))
      simp only [regret, Nat.sub_self, range_zero, sum_empty, zero_add]
      split <;> linarith
    · rename_i h
      by_cases he : t % 2 = 0
      · rw [ite_eq_right (by omega : (t + 1) % 2 ≠ 0)]
        have htest : W.regret ω (W.state ω t) t u ≤ W.budget (W.state ω t).1 := by
          by_cases hz : t = 0
          · subst t
            simpa [regret, state, budget] using hi
          have ht : testRound t := ⟨hz, he⟩
          exact ((W.test_max O ht hc).2 u hu).trans (le_of_not_gt fun hlt => h ⟨ht, hlt⟩)
        linarith
      · rw [ite_eq_right he] at hprev
        rw [ite_eq_left (by omega : (t + 1) % 2 = 0)]
        linarith

theorem phase_cost_le_twice (hL : 0 ≤ L) (hi : 2 * (L * D) ≤ W.initial)
    (hcert : W.strategy.Certified W.anchor D r)
    (hc : W.strategy.Consistent O ω t) (hg : ∀ i < t, ‖(ω i).2‖ ≤ L)
    {u : Space n} (hu : u ∈ C.carrier) :
    W.regret ω (W.state ω t) t u ≤ 2 * W.budget (W.state ω t).1 := by
  have hd : 0 ≤ D := by simpa using C.diameter u hu u hu
  have hld := mul_nonneg hL hd
  have h0 : 0 ≤ W.initial := by linarith
  have h := W.phase_cost O hL h0 hcert hc hg hu
  have := W.initial_le h0 (W.state ω t).1
  split at h <;> linarith

/-- Completed phases cost at most twice the difference between the current
and first budgets. A restart discards the old phase before the current play. -/
theorem accumulated_cost (hL : 0 ≤ L) (hi : 2 * (L * D) ≤ W.initial)
    (hcert : W.strategy.Certified W.anchor D r)
    (hc : W.strategy.Consistent O ω t) (hg : ∀ i < t, ‖(ω i).2‖ ≤ L)
    {u : Space n} (hu : u ∈ C.carrier) :
    ∑ i ∈ range t, W.loss ω i u ≤
      2 * (W.budget (W.state ω t).1 - W.initial) + W.regret ω (W.state ω t) t u := by
  induction t with
  | zero => simp [state, budget, regret]
  | succ t ih =>
    have hp : W.strategy.Consistent O ω t := fun i hi => hc i (by omega)
    have hgp : ∀ i < t, ‖(ω i).2‖ ≤ L := fun i hi => hg i (by omega)
    have hprev := ih hp hgp
    rw [sum_range_succ, regret_succ, state, advance]
    split
    · have hcost := W.phase_cost_le_twice O hL hi hcert hp hgp hu
      have hz : W.regret ω ((W.state ω t).1 + 1, t) t u = 0 := by simp [regret]
      rw [hz, budget_succ]
      linarith
    · linarith

/-- Regret-budget doubling reduction. A full-horizon bound is needed only
for guesses whose budget covers `U`. The current phase can stop at any time,
including just before a test, and the algorithm never reads `U`. -/
theorem linear_bound (hw : W.WorkOnly) (hL : 0 ≤ L) (hi : 2 * (L * D) ≤ W.initial)
    (hcert : ∀ j, (W.phase j).Certified W.anchor D r)
    (hsafe : ∀ j, U ≤ W.budget j → (W.phase j).LinearBound W.anchor D L r T (W.budget j)) :
    W.strategy.LinearBound W.anchor D L r T (4 * max W.initial (2 * U)) := by
  intro C O ω hc hg u hu
  have hd : 0 ≤ D := by simpa using C.diameter u hu u hu
  have ha := W.strategy_certified hw hcert
  have hsum := W.accumulated_cost O hL hi ha hc hg hu
  have hlast := W.phase_cost_le_twice O hL hi ha hc hg hu
  have hcap := W.budget_ceiling O hw hL hsafe le_rfl hc hg
  change ∑ i ∈ range T, W.loss ω i u ≤ _
  linarith [mul_nonneg hL hd]

/-- Simultaneous pathwise guarantee against adaptive convex losses. The family
of workers and all its budgets are fixed before the true radius is quantified. -/
theorem reduction (hw : W.WorkOnly) (hL : 0 ≤ L) (hi : 2 * (L * D) ≤ W.initial)
    (hcert : ∀ j, ∀ r : ℝ, 0 < r → (W.phase j).Certified W.anchor D r)
    (target : ℝ → ℝ)
    (hsafe : ∀ r : ℝ, 0 < r → 2 * r ≤ D → ∀ j, target r ≤ W.budget j →
      (W.phase j).LinearBound W.anchor D L r T (W.budget j)) :
    (∀ r : ℝ, 0 < r → W.strategy.Certified W.anchor D r) ∧
    ∀ r : ℝ, 0 < r → 2 * r ≤ D →
      W.strategy.Guarantees W.anchor D L r T (4 * max W.initial (2 * target r)) :=
  ⟨fun r hr => W.strategy_certified hw (fun j => hcert j r hr),
    fun r hr hd => Strategy.guarantees_of_linear
      (W.linear_bound hw hL hi (fun j => hcert j r hr) (hsafe r hr hd))⟩

end Unknown.Testing
end Lemmata.RollingBallRegret
