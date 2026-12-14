module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Costs

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Charge all rows and positions at once. The critical terms are
the exceptional witness failures and the forbidden triples.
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

lemma load_ok : 7/8 + 64 * cost2 s k L * loadLimit n L ≤ 15/16 := by
  have hp := c.Lp
  have hn := c.np
  unfold loadLimit
  refine add_le_of_le_sub_left ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.pair_le
    (by norm_num : (0:ℝ) ≤ 64)) (by positivity)).trans ?_
  field_simp
  norm_num

lemma collisions : (4*k:ℝ)*((4*k:ℝ)/((2*s:ℕ):ℝ)) ≤ 1/8 := by
  have hb := c.bp
  have hv := c.bmin
  rw [← mul_div_assoc,div_le_iff₀ hb]
  push_cast
  linarith [c.room,sq_nonneg (k:ℝ)]

lemma hazard_le :
    (repairs L:ℝ)/((2*s:ℕ):ℝ)+2*riskLimit n L ≤ 10^15*L^2/n := by
  have hp := c.Lp
  have hn := c.np
  rw [← mul_one_div (repairs L:ℝ)]
  refine (add_le_add (mul_le_mul c.Kle c.inv_b (by positivity) (by positivity)) le_rfl).trans ?_
  unfold riskLimit
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  nlinarith [c.L1]

variable (hr : (r:ℝ) ≤ target n L)
include hr

lemma four_all : (r:ℝ) * cost4 s k L ≤ 1/8 := by
  have hn := c.np
  have hp := c.Lp
  have hb := budget_nn k
  have hx := c.xp
  have h4 : 0 ≤ cost4 s k L := by unfold cost4 fourPrice cost; positivity
  refine (mul_le_mul (hr.trans c.tgt_le) c.four_le h4 (by positivity)).trans ?_
  field_simp
  linarith [c.dom (x := 10^308) (by norm_num) (by decide : 48 ≤ 50),pow_pos hp 48]

lemma triple_all : (r:ℝ)*((3*k:ℝ)*((4*k:ℝ)*cost3 s k L)) ≤ 1/8 := by
  have hn := c.np
  have hp := c.Lp
  have hb := budget_nn k
  have hx := c.tp
  have h3 : 0 ≤ cost3 s k L := by unfold cost3 cost; positivity
  have htg : 0 ≤ target n L := by unfold target; positivity
  calc
    _ ≤ target n L * ((3*(101*L))*(4*(101*L)*(10^58*L^5/(n:ℝ)^3))) := by
      have hq := c.khi
      have hc := c.triple_le
      gcongr
    _ ≤ _ := by
      unfold target
      field_simp
      norm_num

lemma joint_all :
    (k:ℝ)*((r:ℝ)*(64*(cost2 s k L*((repairs L:ℝ)/((2*s:ℕ):ℝ)+2*riskLimit n L)))) ≤ 1/8 := by
  have hn := c.np
  have hp := c.Lp
  have h2 : 0 ≤ cost2 s k L := cost_nn (budget_nn _) _ _
  have hρ := c.risk_pos
  have htg : 0 ≤ target n L := by unfold target; positivity
  calc
    _ ≤ 101*L * (target n L * (64 * (10^52*L^4/(n:ℝ)^2 * (10^15*L^2/n)))) := by
      have hq := c.khi
      have hc := c.pair_le
      have hh := c.hazard_le
      gcongr
    _ ≤ _ := by
      unfold target
      field_simp
      norm_num

lemma expense_ok : expense k r (2*s) (repairs L) (budget k) (2*budget k)
    (base (moments L)) (radius (moments L) k) (riskLimit n L) < 1 := by
  change (4*k:ℝ)*((4*k:ℝ)/((2*s:ℕ):ℝ)) +
    (r:ℝ)*(cost4 s k L + (3*k:ℝ)*((4*k:ℝ)*cost3 s k L)) +
    (k:ℝ)*((r:ℝ)*(64*(cost2 s k L*((repairs L:ℝ)/((2*s:ℕ):ℝ)+2*riskLimit n L)))) +
    ((2*s:ℕ):ℝ)*(15/16)^k < 1
  linarith [c.collisions,c.four_all hr,c.triple_all hr,c.joint_all hr,c.no_owner]

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
