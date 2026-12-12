module

public import Lemmata.PerfectComm.Multi.Seed

/-! The value per hit doubles. The rounding allowance falls by twelve
units per level after scaling out the same power of two. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} [Fintype α]
  {b J i r d h A : ℕ}

def rate (A b i : ℕ) := (A+46*256*i)*b^2*2^i

theorem lift (pg : Perfect G) (pj : 0 < J) (size : 8*J ≤ b)
    (start : Seed G b J A) (levels : i+r=J) :
    CanDiscount G b (4*2^i) ((12*J+12*r)*2^i) (256*(b*2^i)) (rate A b i) := by
  induction i generalizing r with
  | zero =>
    have eq : r = J := by omega
    rw [eq,show 12*J+12*J = 24*J by omega]
    simp only [rate, pow_zero,mul_one,mul_zero,add_zero]
    intro w V P nn legal inside
    exact start nn legal inside
  | succ i ih =>
    have prev : CanDiscount G b (4*2^i) ((12*J+12*(r+1))*2^i) (256*(b*2^i)) (rate A b i) := ih (by omega)
    have pos : 0 < (2:ℕ)^i := by positivity
    have bk : b ≤ b*2^i := Nat.le_mul_of_pos_right _ pos
    have cap : (4*2^i)*b ≤ 4*(b*2^i) := le_of_eq (by ring)
    have low : (12*J+12*(r+1))*2^i ≤ 3*(b*2^i) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have time : (12*J+12*r)*2^(i+1)+2*(4*2^i)+1 ≤ 2*((12*J+12*(r+1))*2^i) := by
      rw [pow_succ]
      linarith only [pos]
    have deep : 8*(b*2^i) ≤ 256*(b*2^(i+1)) := by rw [pow_succ]; nlinarith
    rw [show 4*2^(i+1)=2*(4*2^i) by ring]
    have step : CanDiscount G b (2*(4*2^i)) ((12*J+12*r)*2^(i+1)) (256*(b*2^(i+1)))
        (rate A b i + rate A b i + 46*b*(256*(b*2^(i+1)))) :=
      increase pg (by omega) bk cap low time deep prev
    have cost : rate A b i + rate A b i + 46*b*(256*(b*2^(i+1))) = rate A b (i+1) := by
      unfold rate
      ring
    rwa [cost] at step

theorem at_order : ∃ h A : ℕ, 8 ≤ h ∧
    ∀ d : ℕ, ∀ {α : Type} [Fintype α] {G : SimpleGraph α},
      Perfect G → Fintype.card α < 2^((d+1)*2^d) →
      Can (game G) ((A+46*256+6)*h^2*(d+1)^3*2^d) := by
  obtain ⟨h,A,hh,base⟩ := initial
  refine ⟨h,A,hh,?_⟩
  intro d α _ G pg ord
  let J := d+1
  let b := h*J
  have pj : 0 < J := Nat.succ_pos _
  have size : 8*J ≤ b := Nat.mul_le_mul_right _ hh
  have sb : J ≤ b := by omega
  have pos : 0 < (2:ℕ)^d := by positivity
  have start : Seed G b J A := base J pj pg
  have go : CanDiscount G b (4*2^d) ((12*J+12*1)*2^d) (256*(b*2^d)) (rate A b d) := lift pg pj size start (show d+1=J from rfl)
  have tn : J*2^d ≤ (12*J+12*1)*2^d := Nat.mul_le_mul_right _ (by omega)
  have en : J*2^d ≤ 256*(b*2^d) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply (conclude go ord tn en).pad
  have ratebd : rate A b d ≤ (A+46*256)*J*b^2*2^d := by
    unfold rate
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold J; nlinarith))
  have names : 2*b*(J*2^d+2) ≤ 6*J*b^2*2^d := by
    have jp : 1 ≤ J*2^d := by exact Nat.mul_pos pj pos
    have small : J*2^d+2 ≤ 3*(J*2^d) := by omega
    have big : b ≤ b^2 := by nlinarith
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 big)).trans
    apply (Nat.mul_le_mul_left _ small).trans_eq
    ring
  exact (Nat.add_le_add ratebd names).trans_eq (by unfold b J; ring)

end Lemmata.PerfectComm.Multi
