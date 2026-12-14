module

public import Lemmata.PerfectComm.Weighted.Round

/-! The uniform deterministic protocol under three induced cycle exclusions. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} [Fintype α] {G : SimpleGraph α} {P : Promise α}
  {V : Finset α} {k C D j n : ℕ} {c r : ℝ}

private lemma play (p : Rates c r k C (D*k)) (alt : Alternative G c)
    (hn : Fintype.card α ≤ 2^n) (legal : P ≤ game G) (inside : Inside P V)
    (size : V.card < 2^(k*j)) : Can P (j * roundCost k C (D*k) n) := by
  induction j generalizing V P with
  | zero =>
    rw [zero_mul]
    simp only [mul_zero,pow_zero] at size
    exact inside_empty inside (by omega)
  | succ j ih =>
    rw [Nat.succ_mul,add_comm]
    apply round p alt hn legal inside
    intro Q hq Y small hin
    apply ih hq hin
    rw [Nat.mul_succ,pow_add,mul_comm] at size
    exact Nat.lt_of_mul_lt_mul_left (small.trans_lt size)

private lemma total_bits (pk : 0 < k) (C D : ℕ) :
    (k+1)*roundCost k C (D*k) (k*k) ≤ (4*C*(D+4))*k^3 := by
  have ek : D*k+1 ≤ (D+1)*k := by rw [Nat.add_mul,one_mul]; omega
  have nk : k*k+2 ≤ 3*(k*k) := by nlinarith
  unfold roundCost listCost
  calc
    _ ≤ (2*k)*((C*k)*(2*((D+1)*k)) + (C*(3*(k*k)) + C*(3*(k*k)))) := by
      have hk : k+1 ≤ 2*k := by omega
      exact Nat.mul_le_mul hk (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ek))
        (Nat.add_le_add (Nat.mul_le_mul_left _ nk) (Nat.mul_le_mul_left _ nk)))
    _ = _ := by ring

/-- The scale is within one of the square root of the binary logarithm.
The convention at n=0 gives a positive scale for the empty graph. -/
def scale (n : ℕ) := (Nat.log 2 n).sqrt + 1

lemma order_bound (n : ℕ) : n < 2^(scale n * scale n) := by
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
  exact Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _)

private theorem fixed (p : Rates c r k C (D*k)) (alt : Alternative G c)
    (ord : Fintype.card α < 2^(k*k)) :
    Can (game G) ((4*C*(D+4))*k^3) := by
  have inside : Inside (game G) univ := fun _ _ _ _ _ _ => mem_univ _
  have h : (univ : Finset α).card < 2^(k*(k+1)) := by
    rw [card_univ]
    exact ord.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  exact (play p alt ord.le le_rfl inside h).pad (total_bits p.pk C D)

/-- One absolute bit coefficient suffices for all input orders. -/
theorem communication_bound :
    ∃ A : ℕ, ∀ {α : Type} [Fintype α] {G : SimpleGraph α},
      Free G → Can (game G) (A * (scale (Fintype.card α))^3) := by
  obtain ⟨c,pc,uc,alt⟩ := weighted_alternative
  obtain ⟨C,D,rates⟩ := choose_rates pc uc
  refine ⟨4*C*(D+4),?_⟩
  intro α _ G free
  obtain ⟨r,p⟩ := rates (scale (Fintype.card α)) (Nat.succ_pos _)
  exact fixed p (alt free) (order_bound _)

end Lemmata.PerfectComm.Weighted
