module

public import Lemmata.TspBounds.TspKit.PrismEntry

@[expose] public section

namespace Lemmata.TspBounds

/-! Local upward rounding once per switch. The small excess is also
bounded relatively, which permits the same rational upper table to
certify signed moment inequalities for the exact weights. -/
noncomputable section
namespace Prism.Tensor
open Real Typical
set_option maxHeartbeats 1300000
def base10 : ℕ := 10^12
def extra : ℝ := 1.000000001
def approx (x : ℝ) := taylor (x/128)^128

lemma approx_exp {x : ℝ} (h : |x| ≤ 128) : exp x ≤ approx x := by
  have ht : |x/128| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<128)];linarith
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (series ht) 128)
  rw [← Real.exp_nat_mul]
  exact le_of_eq (by push_cast;congr 1;ring)

def close (t n : ℕ) :=
  exp (-((t:ℝ)/1000)) * base10 ≤ n ∧
  (n:ℝ) ≤ extra * (exp (-((t:ℝ)/1000)) * base10)

lemma enclose {t n : ℕ}
    (h : (t:ℝ) ≤ 128000)
    (hu : approx (-((t:ℝ)/1000)) * base10 ≤ n)
    (hl : (n:ℝ) * approx ((t:ℝ)/1000) ≤ extra * base10) : close t n := by
  have ht : |(t:ℝ)/1000| ≤ 128 := by rw [abs_of_nonneg (by positivity)];linarith
  constructor
  · exact (mul_le_mul_of_nonneg_right (approx_exp (by rwa [abs_neg])) (by positivity : 0 ≤ (base10:ℝ))).trans hu
  rw [exp_neg,← mul_assoc,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (approx_exp ht) (by positivity : 0 ≤ (n:ℝ))).trans hl

lemma toll_0 : close 0 1000000000000 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

lemma toll_3004 : close 3004 49588317861 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

lemma toll_1890 : close 1890 151071808837 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

lemma toll_2360 : close 2360 94420223197 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

lemma toll_4894 : close 4894 7491396878 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

lemma toll_2572 : close 2572 76382627303 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

lemma toll_2898 : close 2898 55133376617 := by
  apply enclose <;> norm_num [approx,base10,extra,taylor]

end Prism.Tensor
