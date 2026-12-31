module

public import Lemmata.RollingBallRegret.Unknown.Minimax
public import Lemmata.RollingBallRegret.Unknown.Ratio
public import Mathlib.Tactic

/-! Calls for square-root regret. The constants in the comparison depend
only on the fixed ratio ρ = r/D strictly between zero and one half. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real
variable {ρ D L : ℝ} {T m n : ℕ}

/-- The budget calculation applies to either promise class. -/
def RateBounds (V : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
    0 < L → 0 < r → 2 * r ≤ D →
    c * rate D L T m r ≤ V T m D L r ∧ V T m D L r ≤ 64000000000 * rate D L T m r

namespace RateBounds
variable {V : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ} (h : RateBounds V)
include h

theorem fixed_ratio (hρ : 0 < ρ) (hd : 2 * ρ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L : ℝ, 0 < D → 0 < L →
        c * (baseline D L T * (1 + log (2 * T) / √m)) ≤ V T m D L (ρ * D) ∧
        V T m D L (ρ * D) ≤ C * (baseline D L T * (1 + log (2 * T) / √m)) := by
  obtain ⟨k, hk, bounds⟩ := h
  obtain ⟨c, C, hc, hC, cmp⟩ := Ratio.compare hρ hd
  refine ⟨k * c, 64000000000 * C, by positivity, by positivity, ?_⟩
  intro T m ht hm D L hD hL
  obtain ⟨lo, hi⟩ := bounds T m ht hm D L (ρ * D) hL (by positivity) (by nlinarith)
  obtain ⟨hl, hu⟩ := cmp T m ht hm D L hD hL
  rw [mul_assoc k, mul_assoc 64000000000]
  exact ⟨(mul_le_mul_of_nonneg_left hl hk.le).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

/-- Uniform in D, L and all positive horizons, without a monotonicity
assumption on the call schedule. -/
theorem sqrt_regret_iff (hρ : 0 < ρ) (hd : 2 * ρ < 1)
    (calls : ℕ → ℕ) (hm : ∀ T, 0 < T → 0 < calls T) :
    (∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 0 < T → ∀ D L : ℝ, 0 < D → 0 < L →
      V T (calls T) D L (ρ * D) ≤ K * baseline D L T) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 0 < T → log (2 * T) ^ 2 ≤ B * calls T) := by
  obtain ⟨c, C, hc, hC, cmp⟩ := h.fixed_ratio hρ hd
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨(K / c) ^ 2, by positivity, ?_⟩
    intro T ht
    have hp := hm T ht
    have hh := (cmp T _ ht hp 1 1 zero_lt_one zero_lt_one).1.trans
      (h T ht 1 1 zero_lt_one zero_lt_one)
    rw [mul_left_comm, mul_comm K] at hh
    have hb : 0 < baseline 1 1 T := by unfold baseline; positivity
    have he := le_of_mul_le_mul_left hh hb
    have hl : log (2 * T) ≤ K / c * √(calls T) := by
      rw [← div_le_iff₀ (by positivity), le_div_iff₀ hc]
      linarith
    have hn := log_nonneg (show (1 : ℝ) ≤ 2 * T by
      linarith [show (1 : ℝ) ≤ T by exact_mod_cast ht])
    simpa only [mul_pow, sq_sqrt (Nat.cast_nonneg _)] using pow_le_pow_left₀ hn hl 2
  rintro ⟨B, hB, h⟩
  refine ⟨C * (1 + √B), by positivity, ?_⟩
  intro T ht D L hD hL
  have hp := hm T ht
  have hb : 0 < baseline D L T := by unfold baseline; positivity
  have hl : log (2 * T) / √(calls T) ≤ √B := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, sq_sqrt hB.le, sq_sqrt (by positivity)]
    exact h T ht
  apply (cmp T _ ht hp D L hD hL).2.trans
  rw [mul_assoc C, mul_comm (1 + √B)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right hl 1) hb.le) hC.le

end RateBounds

theorem fixed_ratio (hρ : 0 < ρ) (hd : 2 * ρ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L : ℝ, 0 < D → 0 < L →
        c * (baseline D L T * (1 + log (2 * T) / √m)) ≤ minimaxValue T m D L (ρ * D) ∧
        minimaxValue T m D L (ρ * D) ≤ C * (baseline D L T * (1 + log (2 * T) / √m)) :=
  RateBounds.fixed_ratio two_sided_minimax hρ hd

/-- Uniform in D, L and all positive horizons, without a monotonicity
assumption on the call schedule. -/
theorem sqrt_regret_iff (hρ : 0 < ρ) (hd : 2 * ρ < 1)
    (calls : ℕ → ℕ) (hm : ∀ T, 0 < T → 0 < calls T) :
    (∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 0 < T → ∀ D L : ℝ, 0 < D → 0 < L →
      minimaxValue T (calls T) D L (ρ * D) ≤ K * baseline D L T) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 0 < T → log (2 * T) ^ 2 ≤ B * calls T) :=
  RateBounds.sqrt_regret_iff two_sided_minimax hρ hd calls hm

/-- At the endpoint the original simultaneous strategy with one call
already suffices. Its certification still ranges over every radius. -/
theorem one_call_ball (a : Space n) (ht : 0 < T) (hD : 0 < D) (hL : 0 < L) :
    ∃ A : Strategy (Space n) 1, (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      A.Guarantees a D L (D / 2) T (64000000000 * baseline D L T) := by
  obtain ⟨A, cert, guar⟩ := upper a hD hL ht (by decide : 0 < 1)
  exact ⟨A, cert, by simpa only [rate_ball] using guar (D / 2) (by positivity) (by linarith)⟩

end Lemmata.RollingBallRegret.Unknown
