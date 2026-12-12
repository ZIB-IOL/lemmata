module

public import Lemmata.PerfectComm.Multi.Scheme

/-! At L binary digits the deterministic bit budget is at most
A L (1 + floor(log₂ L))². The integer A is independent of the graph. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {d A L : ℕ}

def budget (A N : ℕ) := A * digits N * (digits (digits N))^2

lemma limits (pl : 0 < L) :
    ∃ d : ℕ, L ≤ (d+1)*2^d ∧ (d+1)*2^d ≤ 4*L ∧ d+1 ≤ 2*digits L := by
  have test : L ≤ (digits L+1)*2^digits L := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    rw [digits]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have ex : ∃ d : ℕ, L ≤ (d+1)*2^d := ⟨digits L,test⟩
  let d := Nat.find ex
  have low : L ≤ (d+1)*2^d := Nat.find_spec ex
  have cap : d ≤ digits L := Nat.find_min' ex test
  have pos : 0 < digits L := by unfold digits; omega
  refine ⟨d,low,?_,by omega⟩
  by_cases z : d = 0
  · rw [z,pow_zero]; omega
  · have prior : ¬ L ≤ (d-1+1)*2^(d-1) := Nat.find_min ex (show d-1 < d by omega)
    have prev := show d*2^(d-1) < L by simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using prior
    have fac := Nat.mul_le_mul_right (2^(d-1)) (show d+1 ≤ 2*d by omega)
    have eq : (2:ℕ)^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [eq]
    linarith only [fac,prev]

lemma cost (A : ℕ) (width : (d+1)*2^d ≤ 4*L) (steps : d+1 ≤ 2*digits L) :
    A*(d+1)^3*2^d ≤ (16*A)*L*(digits L)^2 := by
  have h := Nat.mul_le_mul_left A (Nat.mul_le_mul width (Nat.pow_le_pow_left steps 2))
  apply le_trans _ (le_trans h _)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

theorem communication_bound :
    ∃ A : ℕ, ∀ {α : Type} [Fintype α] {G : SimpleGraph α},
      Perfect G → Can (game G) (budget A (Fintype.card α)) := by
  obtain ⟨h,A,_,go⟩ := at_order
  refine ⟨16*((A+46*256+6)*h^2),?_⟩
  intro α _ G pg
  let N := Fintype.card α
  have base : N < 2^digits N := by
    rw [digits]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  obtain ⟨d,low,high,steps⟩ := limits (show 0 < digits N by unfold digits; omega)
  have ord := base.trans_le (Nat.pow_le_pow_right (by decide) low)
  exact (go d pg ord).pad (cost _ high steps)

end Lemmata.PerfectComm.Multi
