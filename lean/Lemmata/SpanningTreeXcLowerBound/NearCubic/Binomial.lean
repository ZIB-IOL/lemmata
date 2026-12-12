module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Layer

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A lower estimate at a prescribed distance from the central binomial coefficient. -/

namespace BranchingScale
open Real BranchingLayer
noncomputable section

lemma exp_one_four : exp 1 ≤ 4 := by
  have he : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num : (1:ℝ)/2 < 1)).trans (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 from by norm_num,exp_add]
  exact (mul_le_mul he he (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma fair_bin (g j : ℕ) (h : j ≤ g) :
    bin g (1/2) j = (g.choose j:ℝ) / 2^g := by
  rw [bin,show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,Nat.add_sub_of_le h,div_pow,one_pow]
  ring

lemma near_mode (g j h : ℕ) (hg : 2*j+h = g) :
    1 ≤ ((2*j:ℕ)+1:ℝ) * 2^h * bin g (1/2) j := by
  subst g
  have hm := bin_mode (g := 2*j) (s := j) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by push_cast; ring) (by omega)
  rw [fair_bin _ _ (by omega)] at hm
  rw [fair_bin _ _ (by omega),pow_add]
  have hc : ((2*j).choose j:ℝ) ≤ (2*j+h).choose j :=
    by exact_mod_cast Nat.choose_le_choose j (Nat.le_add_right _ _)
  refine hm.trans ?_
  field_simp
  gcongr

end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound
