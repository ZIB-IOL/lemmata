module

public import Lemmata.TspBounds.TspKit.PrismPlanUniform

@[expose] public section

namespace Lemmata.TspBounds

/-! The public correction at a single junction. The loss is symmetric
after flipping one mark of each color in the ideal law. -/
noncomputable section
namespace Prism.Strata.Link
open Real Finset TspKit
open scoped BigOperators
set_option maxHeartbeats 1300000

def pair (a b c d : ℝ) := (a*b+c*d)/2
def price (a b c d : ℝ) := 1-0.6*pair a b c d
def loss (a b c d : ℝ) := -log (price a b c d)

variable {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)

lemma chord_end : exp (-0.448) ≤ 0.64 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.448) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  linarith only [he]
lemma chord {x : ℝ} (hx : |x| ≤ 1) : exp (-0.448*x^2) ≤ 1-0.36*x^2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,one_pow] at ht
  have he := LogChord.convex (sq_nonneg _) ht 0 (-0.448)
  unfold LogChord.blend at he
  rw [exp_zero] at he
  refine le_trans (le_of_eq ?_) (he.trans ?_)
  · congr 1;ring
  linarith only [mul_le_mul_of_nonneg_left chord_end (sq_nonneg x)]

lemma log_step {x y : ℝ} (hx : 0.4 ≤ x) (hy : 0.4 ≤ y) :
    log x-log y ≤ 2.5*|x-y| := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.4) hx
  have hq := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.4) hy
  rw [← log_div hp.ne' hq.ne']
  refine (log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  linarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_right hy (abs_nonneg (x-y))]

lemma log_lip {x y : ℝ} (hx : 0.4 ≤ x) (hy : 0.4 ≤ y) :
    |log x-log y| ≤ 2.5*|x-y| := by
  rw [abs_sub_le_iff]
  exact ⟨log_step hx hy,by rw [abs_sub_comm];exact log_step hy hx⟩

include ha hb hc hd

lemma abs_pair : |pair a b c d| ≤ 1 := by
  have he := mul_le_mul ha hb (abs_nonneg _) zero_le_one
  have hf := mul_le_mul hc hd (abs_nonneg _) zero_le_one
  rw [← abs_mul,abs_le] at he hf
  rw [pair,abs_le]
  constructor <;> linarith only [he,hf]
lemma bounds : 0.4 ≤ price a b c d ∧ price a b c d ≤ 1.6 := by
  unfold price
  constructor <;> linarith only [abs_le.mp (abs_pair ha hb hc hd)]
lemma pos : 0 < price a b c d :=
  lt_of_lt_of_le (by norm_num) (bounds ha hb hc hd).1
lemma abs_loss : |loss a b c d| ≤ 2 := by
  have hh := bounds ha hb hc hd
  have he := log_lip hh.1 (by norm_num : (0.4:ℝ) ≤ 1)
  have ht : |price a b c d-1| ≤ 0.6 := by rw [abs_le];constructor <;> linarith only [hh]
  rw [loss,abs_neg]
  rw [log_one,sub_zero] at he
  linarith only [he,ht]

lemma opposite :
    loss a b c d + loss (-a) b (-c) d ≤ 0.448*pair a b c d ^ 2 := by
  have hu : price a b c d * price (-a) b (-c) d = 1-0.36*pair a b c d ^ 2 := by
    unfold price pair
    ring
  have hp := pos ha hb hc hd
  have hq := pos (by rwa [abs_neg] : |-a| ≤ 1) hb (by rwa [abs_neg] : |-c| ≤ 1) hd
  have he := chord (abs_pair ha hb hc hd)
  rw [← hu] at he
  have hh := (le_log_iff_exp_le (mul_pos hp hq)).mpr he
  rw [log_mul hp.ne' hq.ne'] at hh
  unfold loss
  linarith only [hh]

end Prism.Strata.Link
