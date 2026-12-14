module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Powers

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The initial pool has exactly one extra label per repair block.
Incidence pruning and the final restriction fit in that reserve.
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

lemma repair_price : (repairs L:ℝ)/bulk n L ≤ riskLimit n L/16 := by
  have hd := c.dp
  have hn := c.np
  have hp := c.Lp
  have h := mul_le_mul_of_nonneg_left c.dlo hp.le
  unfold riskLimit
  refine (div_le_div_of_nonneg_right c.Kle hd.le).trans ?_
  field_simp
  nlinarith [c.dlo,mul_pos hd hp]

lemma pruning (hr : (r:ℝ) ≤ target n L) :
    (r:ℝ)*((repairs L*(repairs L+1):ℕ):ℝ) ≤
      (((2*s+bulk n L)-2*s:ℕ):ℝ)*loadLimit n L := by
  have hp := c.Lp
  have hn := c.np
  have hd := c.dp
  rw [Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hh : ((repairs L:ℝ)+1) ≤ 10002*L := by linarith [c.Kle,c.L1]
  calc
    _ ≤ target n L * (10001*L*(10002*L)) := by
      have hq : 0 ≤ target n L := le_trans (by positivity) hr
      have hk := c.Kle
      gcongr
    _ ≤ (bulk n L:ℝ)*loadLimit n L := by
      unfold target loadLimit
      field_simp
      nlinarith [c.dlo,mul_pos hd hp]

lemma tiny_bound (hr : (r:ℝ) ≤ target n L) :
    (r:ℝ)*((2*s+bulk n L:ℕ):ℝ)*rare n ≤ tiny n := by
  have hn := c.np
  have hh : ((2*s+bulk n L:ℕ):ℝ) ≤ n := by exact_mod_cast c.reserved
  unfold rare tiny
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (hr.trans c.tgt_le) hh
    (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^2000)).trans ?_
  rw [← pow_succ,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ c.n1 (by decide)

theorem support_params (hr : (r:ℝ) ≤ target n L) :
    SupportParams n (2*s+bulk n L) r s (4*k-3) (bulk n L) (repairs L)
      (loadLimit n L) (rare n) (riskLimit n L) (tiny n) := by
  have hp := c.Lp
  have hn := c.np
  exact ⟨Nat.le_add_right _ _,c.ratio_size,c.pruning hr,c.tiny_bound hr,
    by unfold loadLimit; positivity,c.dpos,c.spos,c.ample,by unfold rare; positivity,
    c.risk_pos,c.repair_price,c.repair_tail⟩

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
