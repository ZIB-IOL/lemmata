module

public import Lemmata.RollingBallRegret.Unknown.NameCode
public import Mathlib.Tactic

/-! Explicit bounds on the number of tags. The quadratic exponent
counts at most N+1 lines with 4096N unit steps per line. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open LowerUnits Real
variable {N T m : ℕ} {C : ℝ} (U : LowerUnits T m C)

theorem Code.line_bound (N : ℕ) :
    Fintype.card (Code.Line N) ≤ (N + 2) ^ (24580 * N + 2) := by
  have ha : N * (N ^ 4) + (N + 1) + 1 ≤ (N + 2) ^ 6 := by
    calc
      _ = N ^ 5 + (N + 2) := by ring
      _ ≤ (N + 2) ^ 5 + (N + 2) ^ 5 := by
        gcongr
        · omega
        · simpa using Nat.pow_le_pow_right (by omega : 0 < N + 2) (by decide : 1 ≤ 5)
      _ ≤ _ := by rw [pow_succ (N + 2) 5, ← mul_two]; gcongr; omega
  simp only [Line, Axis, Guess, Copy, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  calc
    _ ≤ (N + 2) * (((N + 2) ^ 4) ^ N * (((N + 2) ^ 6) ^ (4096 * N) * (N + 2))) := by
      gcongr <;> omega
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_succ, ← pow_add, mul_comm, ← pow_succ]
      congr 1
      omega

theorem Code.book_bound (N : ℕ) :
    Fintype.card (Code.Book N) ≤ (N + 2) ^ (24584 * (N + 1) ^ 2) := by
  have ha : Fintype.card (Line N) + 1 ≤ (N + 2) ^ (24580 * N + 3) := by
    have := line_bound N
    rw [pow_succ (N + 2) (24580 * N + 2)]
    have hp : 0 < (N + 2) ^ (24580 * N + 2) := by positivity
    nlinarith
  unfold Book
  rw [ Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    show Fintype.card (Copy N) = N + 1 from Fintype.card_fin _]
  calc
    _ ≤ (N + 2) * (((N + 2) ^ (24580 * N + 3)) ^ (N + 1)) :=
      Nat.mul_le_mul (show N + 1 ≤ N + 2 by omega) (Nat.pow_le_pow_left ha (N+1))
    _ ≤ _ := by
      rw [← pow_mul, mul_comm, ← pow_succ]
      apply Nat.pow_le_pow_right (by omega)
      nlinarith

theorem name_bound :
    Fintype.card (Name U) ≤ (slots T m + 2) ^ (24584 * (slots T m + 1) ^ 2) :=
  (Fintype.card_le_of_injective Code.book Code.injective).trans (Code.book_bound _)

theorem log_names : log (Fintype.card (Name U)) ≤
    100000 * (slots T m : ℝ) ^ 2 * log (slots T m + 2) := by
  have hn : (1 : ℝ) ≤ slots T m := by exact_mod_cast slots_pos U.ht U.hm
  have hl := log_nonneg (show (1 : ℝ) ≤ slots T m + 2 by linarith)
  by_cases hz : Fintype.card (Name U) = 0
  · rw [hz, Nat.cast_zero, log_zero]
    positivity
  have h := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr (name_bound U))
  rw [Nat.cast_pow, log_pow] at h
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hl)

end Lemmata.RollingBallRegret.Unknown.Tree
