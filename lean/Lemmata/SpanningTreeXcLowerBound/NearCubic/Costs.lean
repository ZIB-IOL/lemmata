module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Rates

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Per-factor costs at a pair, at a given triple, and for the two
ways that four or more labels could interfere.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open Filter
variable {n s k r : ℕ} {L : ℝ}

def cost2 (s k : ℕ) (L : ℝ) := cost (budget k) (base (moments L)) (2*s) 2 2
def cost3 (s k : ℕ) (L : ℝ) := cost (budget k) (base (moments L)) (2*s) 3 3
def cost4 (s k : ℕ) (L : ℝ) := fourPrice (2*budget k) (radius (moments L) k) (2*s) (4*k)
namespace Scale
variable (c : Scale n s k L)
include c
set_option exponentiation.threshold 2500

lemma pair_le : cost2 s k L ≤ 10^52*L^4/(n:ℝ)^2 := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.tp
  have hi := c.inv_bt
  unfold cost2 cost
  rw [Nat.cast_ofNat,← mul_one_div (2:ℝ)]
  refine (mul_le_mul c.budget_upper (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hi (by norm_num)) 2) (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

lemma triple_le : cost3 s k L ≤ 10^58*L^5/(n:ℝ)^3 := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.tp
  have hi := c.inv_bt
  unfold cost3 cost
  rw [Nat.cast_ofNat,← mul_one_div (3:ℝ)]
  refine (mul_le_mul c.budget_upper (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hi (by norm_num)) 3) (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

lemma budget2 : 2*budget k ≤ 10^41*L^2 := by linarith [c.budget_upper,sq_nonneg L]

lemma four_large :
    cost (2*budget k) (radius (moments L) k) (2*s) (4*k) 4 ≤ 10^98*L^18/(n:ℝ)^4 := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.xp
  have hk : ((4*k:ℕ):ℝ) ≤ 404*L := by push_cast; linarith [c.khi]
  unfold cost
  rw [← mul_one_div ((4*k:ℕ):ℝ)]
  refine (mul_le_mul c.budget2 (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hk c.inv_bx (by positivity) (by positivity)) 4)
    (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

lemma four_labels :
    cost ((3*(2*budget k)/(radius (moments L) k)^3)^4) 1 (2*s) (4*k) 4 ≤
      10^305*L^48/(n:ℝ)^4 := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.xp
  have hb := budget_nn k
  have hk : ((4*k:ℕ):ℝ) ≤ 404*L := by push_cast; linarith [c.khi]
  have hh : 3*(2*budget k)/(radius (moments L) k)^3 ≤ 3*(10^41*L^2)*(10^10*L^3)^3 := by
    rw [← mul_one_div,← one_div_pow]
    have hq := c.budget2
    have hx := c.inv_x
    gcongr
  unfold cost
  rw [mul_one,← mul_one_div ((4*k:ℕ):ℝ)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hh 4)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul hk c.inv_b (by positivity) (by positivity)) 4)
    (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

lemma four_le : cost4 s k L ≤ 10^306*L^48/(n:ℝ)^4 := by
  refine (add_le_add c.four_large c.four_labels).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [pow_le_pow_right₀ c.L1 (by decide : 18 ≤ 48),one_le_pow₀ (n := 48) c.L1]

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
