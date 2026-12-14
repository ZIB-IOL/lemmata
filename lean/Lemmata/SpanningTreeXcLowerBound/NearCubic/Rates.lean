module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Bin

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The fixed-precision stages cost a constant. The final stage costs
O(k^2), even for the auxiliary family at the smaller radius.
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

lemma budget_upper : budget k ≤ 10^40*L^2 := by
  have hh : fine k ≤ 1010*L := by unfold fine; linarith [c.khi]
  have hv : (fine k)^2 ≤ (1010*L)^2 :=
    pow_le_pow_left₀ (by unfold fine; positivity) hh 2
  unfold budget price BranchingLists.rate
  linarith [one_le_pow₀ (n := 2) c.L1]

lemma tp : 0 < base (moments L) := base_pos c.qpos
lemma xp : 0 < radius (moments L) k := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  exact radius_pos c.qpos k

lemma inv_t : 1/base (moments L) ≤ 10^4*L := by
  simp only [base,BranchingLists.theta,BranchingMoment.rho,one_pow,mul_one,one_div,inv_inv]
  linarith [c.qle,c.Lp]

lemma inv_x : 1/radius (moments L) k ≤ 10^10*L^3 := by
  have hp := c.Lp
  have he : 1/radius (moments L) k = 1/base (moments L) * (8*(k:ℝ))^2 := by
    have hk := c.kp
    have hq := c.qpos
    unfold radius base BranchingLists.theta width BranchingMoment.rho
    field_simp
  rw [he]
  refine le_trans (mul_le_mul c.inv_t (pow_le_pow_left₀
    (by positivity : (0:ℝ) ≤ 8*k) (mul_le_mul_of_nonneg_left c.khi (by norm_num)) 2)
    (by positivity) (by positivity)) ?_
  linarith [pow_pos hp 3]

lemma inv_b : 1/((2*s:ℕ):ℝ) ≤ 8/(n:ℝ) := by
  rw [div_le_div_iff₀ c.bp c.np,one_mul]
  exact c.bmin

lemma inv_bt : 1/(((2*s:ℕ):ℝ)*base (moments L)) ≤ 10^5*L/n := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.tp
  rw [← one_div_mul_one_div]
  refine (mul_le_mul c.inv_b c.inv_t (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

lemma inv_bx : 1/(((2*s:ℕ):ℝ)*radius (moments L) k) ≤ 10^11*L^3/n := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.xp
  rw [← one_div_mul_one_div]
  refine (mul_le_mul c.inv_b c.inv_x (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

lemma fit : 4*(k:ℝ) ≤ ((2*s:ℕ):ℝ)*radius (moments L) k := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.xp
  have hb := c.bp
  have hs : 4*(k:ℝ)*(1/(((2*s:ℕ):ℝ)*radius (moments L) k)) ≤ 1 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left c.khi (by norm_num))
      c.inv_bx (by positivity) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hn,one_mul]
    convert c.dom (x := 404*10^11) (by norm_num) (by decide : 4 ≤ 50) using 1
    ring
  rwa [mul_one_div,div_le_one (by positivity)] at hs

lemma fit_small : 3 ≤ ((2*s:ℕ):ℝ)*base (moments L) := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radius_base c.qpos k) (by positivity))
  linarith [c.fit,c.klo,c.big]

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
