module

public import Lemmata.TspBounds.TspKit.DirectedMantissa

@[expose] public section

namespace Lemmata.TspBounds

/-! A cubic expansion on intervals of relative width at most 1/128. -/
noncomputable section
namespace TspKit.Directed
open PacketLog Real Finset
set_option maxHeartbeats 1500000

lemma series_error {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/128) :
    |log (1+x) - (x - x^2/2 + x^3/3)| ≤ 4/1000000000 := by
  have he := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg,abs_of_nonneg hl];linarith) 3
  rw [abs_neg,abs_of_nonneg hl,sub_neg_eq_add] at he
  norm_num [Finset.sum_range_succ] at he
  refine le_trans (le_of_eq ?_) (he.trans ?_)
  · congr 1;ring
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  linarith only [pow_le_pow_left₀ hl hu 4,hu]

lemma cubic_error {n d : ℤ} (hd : 0 < d) (hn : 0 ≤ n) (hu : 128*n ≤ d) :
    |(Q:ℝ)*log (1+(n:ℝ)/d) - cubic n d| ≤ Q*(4/1000000000:ℝ)+1 := by
  have hp := Int.cast_pos (R := ℝ) |>.mpr hd
  have hr : 128*(n:ℝ) ≤ d := by exact_mod_cast hu
  have he := series_error (div_nonneg (Int.cast_nonneg hn) hp.le)
    ((div_le_iff₀ hp).mpr (by linarith))
  have hh := mul_le_mul_of_nonneg_left he Qpos.le
  rw [← abs_of_pos Qpos,← abs_mul,abs_of_pos Qpos,mul_sub] at hh
  have hf := floor_error (Q*(6*n*d*d-3*n*n*d+2*n^3)) (show (0:ℤ) < 6*d^3 by positivity)
  push_cast only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at hf
  unfold cubic
  refine (abs_sub_le ..).trans (add_le_add hh ?_)
  convert hf using 2
  field_simp
  ring

lemma decompose {m : ℕ} (hm : 0 < m) :
    log ((m:ℝ)/Q) = log ((mant m:ℝ)/128) + ((m.log2:ℝ)-42)*log 2 +
      log (1+((128*m-(shift m:ℤ):ℤ):ℝ)/shift m) := by
  have hl := (mant_range hm).1
  have hp : (0:ℝ) < mant m := by exact_mod_cast (show 0 < mant m by omega)
  have he : (0:ℝ) < shift m := by exact_mod_cast (residual_range hm).1
  have hn := (Nat.cast_pos (α := ℝ)).mpr hm
  have ht : (Q:ℝ) = 2^(42:ℕ) := by norm_num [Q]
  have hw : (shift m:ℝ) = mant m*(2:ℝ)^m.log2 := by simp [shift]
  push_cast
  rw [show (1:ℝ)+(128*m-shift m)/shift m = 128*m/shift m by field_simp;ring]
  rw [ht,log_div hn.ne' (by positivity),log_pow,log_div hp.ne' (by norm_num),
    log_div (by positivity) he.ne',log_mul (by norm_num) hn.ne',hw,
    log_mul hp.ne' (by positivity),log_pow]
  push_cast
  ring

lemma log_estimate {m : ℕ} (hm : 0 < m) :
    |(Q:ℝ)*log ((m:ℝ)/Q) - center m| ≤ slack m := by
  obtain ⟨hd,h₀,h₁⟩ := residual_range hm
  have hr : 0 < (shift m:ℤ) := by exact_mod_cast hd
  have hn : (0:ℤ) ≤ 128*m - (shift m:ℤ) := sub_nonneg.mpr (by exact_mod_cast h₀)
  have hk : (128:ℤ)*(128*m - (shift m:ℤ)) ≤ shift m := by
    omega
  have h := cubic_error hr hn hk
  rw [Int.cast_natCast] at h
  have ha := coarse_bound hm
  have hb := floor_error (coarse m * Q) (show (0:ℤ) < billion by decide)
  have hc := floor_error ((m.log2+(50:ℤ))*Q) (show (0:ℤ) < billion by decide)
  rw [decompose hm,center,Int.cast_add,slack,Int.cast_add,Int.cast_ofNat]
  push_cast only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast] at hb hc
  norm_num only [unit,billion,Q,Nat.cast_ofNat,Int.cast_ofNat] at ha hb hc h ⊢
  rw [abs_le] at ha hb hc h ⊢
  constructor <;> linarith only [ha,hb,hc,h]

end TspKit.Directed
