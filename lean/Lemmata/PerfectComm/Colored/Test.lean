module

public import Lemmata.PerfectComm.Colored.Palette

/-! Sample length and the strict gap between the two weighted sample counts. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Colored
open Finset Classical Weighted Iterated
variable {D : ℕ} {p W : ℝ}

def trials (b D : ℕ) := (4*D)*((b+1)*(b*D)+1)

lemma test_gap (pw : 0 < W) (pd : 1 ≤ D) (eq : W = D*p) (r : ℕ) :
    (2:ℝ)^r * (W-p/2)^((4*D)*(r+1)) < (W-p/4)^((4*D)*(r+1)) := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast pd
  have pp : 0 < p := pos_of_mul_pos_right (eq ▸ pw : 0 < (D:ℝ)*p) (by positivity)
  have le : p ≤ W := by nlinarith
  have pa : 0 < W-p/2 := by linarith
  have step : (1 + 1/(4*D)) * (W-p/2) ≤ W-p/4 := by
    have dp : (0:ℝ) < D := by linarith
    field_simp
    nlinarith
  have hg : 2 ≤ (1+1/(4*(D:ℝ)))^(4*D) := by
    have bernoulli (x : ℝ) (px : 0 ≤ x) (n : ℕ) : 1 + (n:ℝ)*x ≤ (1+x)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        push_cast
        have hh : 0 ≤ (n:ℝ)*x*x := by positivity
        linarith only [hh,mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+x)]
    have h := bernoulli (1/(4*D)) (by positivity) (4*D)
    push_cast at h
    have dp : (0:ℝ) < D := by linarith
    apply le_trans _ h
    field_simp
    linarith
  have ratio : (2:ℝ)^r < (1+1/(4*(D:ℝ)))^(4*D*(r+1)) := by
    rw [pow_mul]
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self r)).trans_le
      (pow_le_pow_left₀ (by norm_num) hg _)
  apply (mul_lt_mul_of_pos_right ratio (pow_pos pa _)).trans_le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) step _

end Lemmata.PerfectComm.Colored
