module

public import Lemmata.RollingBallRegret.Unknown.Testing
public import Mathlib.Tactic

/-! Causality, strict testing slots and simulation of the current phase. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Testing
open Finset Strategy
open scoped RealInnerProductSpace
variable {n m : ℕ} (W : Testing n m) {ω τ : Trace n m} {t : ℕ}

theorem advance_congr (s : State) (z : Space n) (h : ∀ i < t, ω i = τ i) :
    W.advance ω s t z = W.advance τ s t z := by
  have he : W.regret ω s t z = W.regret τ s t z := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hp : ∀ j ≤ i, W.localTrace ω s.2 j = W.localTrace τ s.2 j := by
      intro j hj
      unfold localTrace
      rw [h _ (by omega)]
    rw [h _ (by omega), (W.phase s.1).position_prefix hp]
  unfold advance
  rw [he]

theorem state_congr (h : ∀ i < t, ω i = τ i) : W.state ω t = W.state τ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ i < t, ω i = τ i := fun i hi => h i (by omega)
    rw [state, state, ih hp, h t (by omega), W.advance_congr _ _ hp]

theorem past_eq (ω : Trace n m) (t : ℕ) :
    ∀ i < t, past t (fun j => ω j) i = ω i :=
  fun _ hi => dite_eq_left hi

theorem localPast_eq (ω : Trace n m) (t p : ℕ) :
    (fun i : Fin (t - p) => W.localTrace (past t fun j => ω j) p i) =
      fun i : Fin (t - p) => W.localTrace ω p i := by
  funext i
  have := i.isLt
  unfold localTrace
  rw [past_eq _ _ _ (by omega)]

theorem query_eq (ω : Trace n m) (t : ℕ) (j : Fin m) (earlier : Fin j.val → Space n) :
    W.strategy.query t j (fun i => ω i, earlier) =
      W.queryAt ω (W.state ω t) t j earlier := by
  simp only [strategy, W.state_congr (past_eq ω t)]
  unfold queryAt
  rw [W.localPast_eq]
  have he : direction (past t fun i => ω i) (W.state ω t) t = direction ω (W.state ω t) t := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [past_eq _ _ _ (by omega)]
  rw [he]

/-- Every other slot in a testing round is padding. -/
theorem test_slots (ht : testRound t) (j : Fin m) (hj : j ≠ W.first)
    (x : (Fin t → Round (Space n) m) × (Fin j.val → Space n)) :
    W.strategy.query t j x = 0 := by
  simp [strategy, queryAt, ht.2, hj]

theorem play_eq (ω : Trace n m) (t : ℕ) (s : State) (hs : W.state ω (t + 1) = s) :
    W.strategy.position W.anchor ω t =
      (W.phase s.1).position W.anchor (W.localTrace ω s.2) (t - s.2) := by
  by_cases ht : t = 0
  · simp [Strategy.position, ht]
  rw [state] at hs
  simp only [Strategy.position, ite_eq_right ht, strategy, W.state_congr (past_eq ω t),
    W.advance_congr _ _ (past_eq ω t), hs]
  unfold playAt
  rw [W.localPast_eq]
  split
  · rfl
  · rename_i h
    have he : s.2 + (t - s.2) = t := by omega
    simp only [localTrace, he]

variable {D r : ℝ} {C : Body W.anchor D r} (O : Oracle C)

/-- A phase makes no calls at odd one-based times, including after a restart. -/
def WorkOnly : Prop :=
  ∀ j i, i % 2 = 0 → ∀ k x, (W.phase j).query i k x = 0

theorem test_answer (ht : testRound t) (hc : W.strategy.Consistent O ω (t + 1)) :
    (ω t).1 W.first = O.answer (direction ω (W.state ω t) t) := by
  have h := hc t (by omega) W.first
  simpa only [W.query_eq, ite_eq_right ht.1, queryAt, ht.2, ite_true, ht.1, ne_eq,
    not_false_eq_true, and_self, ite_false] using h

/-- At each step the old prefix can either be kept or discarded entirely.
The new starting index is still even. -/
theorem state_bounds (ω : Trace n m) (t : ℕ) :
    (W.state ω t).2 ≤ t ∧ (W.state ω t).2 % 2 = 0 := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state, advance]
    split
    · rename_i h
      exact ⟨Nat.le_succ _, h.1.2⟩
    · exact ⟨ih.1.trans (Nat.le_succ _), ih.2⟩

theorem local_consistent (hw : W.WorkOnly) (t : ℕ) (hc : W.strategy.Consistent O ω t) :
    (W.phase (W.state ω t).1).Consistent O (W.localTrace ω (W.state ω t).2)
      (t - (W.state ω t).2) := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    have prev := ih fun i hi => hc i (by omega)
    generalize hs : W.state ω (t + 1) = s
    have hstep := hs
    rw [state, advance] at hstep
    have hcases : W.state ω t = s ∨ (s.2 = t ∧ t % 2 = 0) := by
      split at hstep
      · rename_i h
        exact Or.inr ⟨by rw [← hstep], h.1.2⟩
      · exact Or.inl hstep
    intro i hi k
    by_cases he : i % 2 = 0
    · rw [hw _ i he]
      simp [localTrace, he, O.at_zero]
    obtain hkeep | ⟨hstart, _⟩ := hcases
    · rw [hkeep] at prev
      by_cases hlt : i < t - s.2
      · exact prev i hlt k
      have hb := W.state_bounds ω t
      rw [hkeep] at hb
      have heq : t = s.2 + i := by omega
      have ht : t % 2 ≠ 0 := by omega
      have h := hc t (by omega) k
      rw [ite_eq_right (by omega : t ≠ 0), W.query_eq, hkeep, queryAt, ite_eq_right ht,
        show t - s.2 = i by omega] at h
      rw [ite_eq_right (by omega : i ≠ 0)]
      simpa only [localTrace, ite_eq_right he, heq] using h
    · omega

/-- The wrapper preserves certification for every possible true radius,
including phases run with an invalid guess. -/
theorem strategy_certified (hw : W.WorkOnly)
    (hcert : ∀ j, (W.phase j).Certified W.anchor D r) :
    W.strategy.Certified W.anchor D r := by
  intro C O ω t hc
  rw [W.play_eq ω t _ rfl]
  have h := W.local_consistent O hw (t + 1) hc
  have hp : (W.state ω (t + 1)).2 ≤ t := by
    have hb := W.state_bounds ω t
    rw [state, advance]
    split <;> simp [hb.1]
  rw [show t + 1 - (W.state ω (t + 1)).2 = t - (W.state ω (t + 1)).2 + 1 by omega] at h
  exact hcert _ C O _ _ h

end Lemmata.RollingBallRegret.Unknown.Testing
