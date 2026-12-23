module

public import Lemmata.TspBounds.TspKit.PrismWalshInterpolate

@[expose] public section

namespace Lemmata.TspBounds

/-! The continuous Fourier coefficients are trapped by the same
two corner inequalities, with one common product for the active roles. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
def coeff (i : Fin 6) (y : Core ℝ) (s : Signs) :=
  ∑ h, wt i s y h * hat (block (corner i s h)) s
def basis (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (s : Signs) :=
  mono i y s * rim B s

lemma block_hat (s k) :
    hat (block k) s = ∑ q, (if below q k then 1 else 0) * row q s := by
  unfold block
  rw [hat_sum]
  refine sum_congr rfl fun q _ => ?_
  cases below q k
  · simp [hat]
  simp only [ite_true,one_mul,row,hat_sum]

lemma basis_zero (i y B) : basis i y B zero = 1 := by
  simp [basis,mono,rim,external,zero,cross,pick]

variable {y : Core ℝ} (hy : ∀ j, allowed (y j))
include hy

theorem interpolate (i s) :
    ∑ q, core (mid i s y) s q * row q s = normal i y * mono i y s * coeff i y s := by
  rw [coeff]
  simp only [core_mid hy,block_hat,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem expand (i B s) :
    hat (fair (mid i s y) B) s = 2 * normal i y * basis i y B s * coeff i y s := by
  rw [fair_eq,interpolate hy,basis]
  ring

theorem upper_bound (i s) (h : cross i s = false) :
    |coeff i y s| ≤ high i s - 0.000001 := by
  refine (abs_sum_le_sum_abs _ univ).trans ?_
  have he (v) : |wt i s y v * hat (block (corner i s v)) s| ≤
      (high i s - 0.000001) * (wt i s y v * mass i (corner i s v)) := by
    rw [abs_mul,abs_of_nonneg (wt_nn hy _ _ _),mul_left_comm (high i s - 0.000001)]
    exact mul_le_mul_of_nonneg_left (cornerUpper _ _ _ h) (wt_nn hy _ _ _)
  refine (sum_le_sum (s := univ) (fun v _ => he v)).trans_eq ?_
  rw [← mul_sum,wt_mass hy,mul_one]

theorem lower_bound (i j) :
    low i j ≤ coeff i y (endpoint i j) := by
  let s := endpoint i j
  have he (v) : low i j * (wt i s y v * mass i (corner i s v)) ≤
      wt i s y v * hat (block (corner i s v)) s := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cornerLower _ _ _) (wt_nn hy _ _ _)
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) (fun v _ => he v))
  rw [← mul_sum,wt_mass hy,mul_one]



omit hy in
lemma core_zero (i s q) (h : cross i s = true) :
    core (Function.update y i 1) s q = 0 := by
  refine prod_eq_zero (mem_univ i) ?_
  cases hq : q i <;> norm_num [h,side,hq,Z]

omit hy in
lemma high_nn (i s) : 0 ≤ high i s := by unfold high;positivity
omit hy in
lemma low_pos (i j) : 0 < low i j := by
  have he : ∀ i j, 0 < lower i j := by decide +kernel
  exact div_pos (by exact_mod_cast he i j) (by norm_num)

end Prism.Strata.Walsh
