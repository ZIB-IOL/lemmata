module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Scale

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Bounds for the pool size, the number of repair blocks and the
moments. All roundings use natural numbers.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open Filter
variable {n s k r : ℕ} {L : ℝ}
namespace Scale
variable (c : Scale n s k L)
include c
set_option exponentiation.threshold 2500

lemma qpos : 0 < moments L := Nat.ceil_pos.mpr (by have := c.Lp; positivity)
lemma qle : (moments L:ℝ) ≤ 1001*L := by
  have hp := c.Lp
  unfold moments
  linarith [c.L1,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1000*L)]

lemma Kle : (repairs L:ℝ) ≤ 10001*L := by
  have hp := c.Lp
  unfold repairs
  linarith [c.L1,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 10000*L)]

lemma dlo : (n:ℝ) ≤ (bulk n L:ℝ) * (2*10^6*L) := by
  have hp := c.Lp
  have hh : 2*10^6*L ≤ n := by
    simpa using c.dom (x := 2*10^6) (by norm_num) (by decide : 1 ≤ 50)
  have he := (div_lt_iff₀ (by positivity : 0 < 10^6*L)).mp (Nat.lt_floor_add_one ((n:ℝ)/(10^6*L)))
  unfold bulk
  linarith

lemma dhi : (bulk n L:ℝ) * (10^6*L) ≤ n :=
  (le_div_iff₀ (by have := c.Lp; positivity)).mp (Nat.floor_le (by have := c.Lp; positivity))

lemma dp : (0:ℝ) < bulk n L := by
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn c.Lp.le,c.dlo,c.np]

lemma dpos : 0 < bulk n L := by exact_mod_cast c.dp

lemma da : (bulk n L:ℝ) * ((4*k-3:ℕ):ℝ) ≤ (n:ℝ)/1000 := by
  have he : ((4*k-3:ℕ):ℝ) ≤ 4*k := by exact_mod_cast Nat.sub_le (4*k) 3
  have hu : ((4*k-3:ℕ):ℝ) ≤ 404*L := by linarith [c.khi]
  linarith [mul_le_mul_of_nonneg_left hu c.dp.le,c.dhi,c.np]

lemma bulk_size : 1000*bulk n L*(4*k-3) ≤ n := by
  have hh : 1000*(bulk n L:ℝ)*((4*k-3:ℕ):ℝ) ≤ n := by linarith [c.da]
  exact_mod_cast hh

lemma ample : 2*(bulk n L*(4*k-3)+(4*k-3)) ≤ s := by
  have hi : 4*k-3 ≤ bulk n L*(4*k-3) := Nat.le_mul_of_pos_left _ c.dpos
  have hs := c.slo
  have hd := c.bulk_size
  rw [Nat.mul_assoc] at hd
  omega

lemma reserved : 2*s + bulk n L ≤ n := by
  have hk := c.kpos
  have hd := c.bulk_size
  have hle := Nat.le_mul_of_pos_right (1000*bulk n L) (show 0 < 4*k-3 by omega)
  have hh := c.shi
  omega

lemma room_h {h : ℕ} (hh : 3*n ≤ 4*h) : 2*s+bulk n L ≤ h := by
  have hk := c.kpos
  have hd := c.bulk_size
  have hle := Nat.le_mul_of_pos_right (1000*bulk n L) (show 0 < 4*k-3 by omega)
  have hh' := c.shi
  omega

lemma ratio_size :
    2*((2*s + bulk n L)-2*s)*(4*k-3) ≤ 2*s + bulk n L := by
  rw [Nat.add_sub_cancel_left]
  have hs := c.slo
  have hd := c.bulk_size
  rw [Nat.mul_assoc] at hd ⊢
  omega

lemma risk_pos : 0 < riskLimit n L := by
  have hn := c.np
  have hp := c.Lp
  unfold riskLimit
  positivity

lemma tgt_le : target n L ≤ (n:ℝ)^3 := by
  unfold target
  exact div_le_self (by positivity) (by linarith [one_le_pow₀ (n := 7) c.L1])

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
