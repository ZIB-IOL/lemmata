module

public import Lemmata.TspBounds.TspKit.TypicalBias

@[expose] public section

namespace Lemmata.TspBounds

/-! A row tilt, extended to every guessed pair of labels. It is
bounded everywhere. On the labels of an actual record, the tilted
expected parity test saves a cubic in the mean squared residual. -/
noncomputable section
namespace Typical
open Real
variable {d b D C x y z u v w : ℝ}

def tilt (D C : ℝ) := if |C| ≤ 1+D then C/(1+D) else 0
def surprise (D C : ℝ) := (1+D)*cosh (tilt D C) - C*sinh (tilt D C)
def penalty (D C : ℝ) := D - C^2/2 + D*C^2/2

lemma tilt_small (D C : ℝ) : |tilt D C| ≤ 1 := by
  unfold tilt
  split
  next h =>
    by_cases hz : 1+D = 0
    · simp [hz]
    have hp : 0 < 1+D := lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm hz)
    rwa [abs_div,abs_of_pos hp,div_le_one hp]
  norm_num

lemma fit {x y u v : ℝ} (h : |x|+|u| ≤ 1) (g : |y|+|v| ≤ 1) :
    |x*y|+|u*v| ≤ 1 := by
  rw [abs_mul,abs_mul]
  have hy : |y| ≤ 1 := by linarith [abs_nonneg v]
  have hv : |v| ≤ 1 := by linarith [abs_nonneg y]
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
    (mul_le_of_le_one_right (abs_nonneg _) hv)).trans h

lemma surprise_up (hh : |D|+|C| ≤ 1) : surprise D C ≤ 1+penalty D C := by
  have hc : |C| ≤ 1+D := by linarith [neg_le_abs D]
  have ht := row_tilt (tilt_small D C)
  unfold surprise tilt penalty at *
  rw [ite_eq_left hc] at ht ⊢
  by_cases hz : 1+D=0
  · have hs : C = 0 := abs_nonpos_iff.mp (by linarith)
    rw [hs]
    simp [hz]
  have hp : 0 < 1+D := lt_of_le_of_ne ((abs_nonneg _).trans hc) (Ne.symm hz)
  have he : C^2*(1-D) ≤ (1+D)*(C/(1+D))^2 := by
    rw [div_pow,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    have hu := mul_nonneg (sq_nonneg (C*D)) hp.le
    linear_combination hu
  have hy : (1+D)*(C/(1+D))=C := mul_div_cancel₀ _ hz
  linear_combination (1+D)*ht + he/2 + sinh (C/(1+D))*hy

lemma spin_exp (a : Bool) (x : ℝ) :
    exp (-(spin a*x)) = cosh x - spin a*sinh x := by
  cases a <;> simp [spin,cosh_eq,sinh_eq] <;> ring

lemma sign_test (a b : Bool) (x : ℝ) :
    (if a = false then exp (-(spin (a ^^ b)*x)) else 0) =
    ((1+spin a)*cosh x - (spin b+spin a*spin b)*sinh x)/2 := by
  rw [spin_exp,spin_mul]
  cases a <;> cases b <;> simp only [spin,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> ring

end Typical
