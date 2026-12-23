module

public import Lemmata.TspBounds.Weave.Switch

@[expose] public section

namespace Lemmata.TspBounds

/-! Reserve 512 bits per n, using only two small rational power comparisons. -/
noncomputable section
namespace Weave

def blocks : ℕ := 27262975
def target : ℕ := 243007488

set_option exponentiation.threshold 2000
set_option maxHeartbeats 800000
lemma power_step : C^312 ≤ (511/512)*(2:ℝ)^208*z^927 := by
  norm_num [C,z]

lemma power_half : 2 * (511/512:ℝ)^512 ≤ 1 := by norm_num

theorem volume :
    2*C^(312*512) ≤ (2:ℝ)^(208*512) * z^(927*512) := by
  have h := pow_le_pow_left₀ (pow_nonneg C_pos.le _) power_step 512
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
  have hp := z_pos
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_assoc (2 * _)]
  exact mul_le_of_le_one_left (by positivity) power_half

theorem scale (n : ℕ) :
    (2:ℝ)^(512*n) * C^(3*(blocks+1)*n) ≤ 2^(2*(blocks+1)*n) * z^(target*n) := by
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg C_pos.le _)) volume (512*n)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
  rw [show 3*(blocks+1)*n = 312*512*(512*n) by unfold blocks; omega,
    show target*n = 927*512*(512*n) by unfold target; omega,
    show 2*(blocks+1)*n = 208*512*(512*n) by unfold blocks; omega]
  exact h

end Weave
