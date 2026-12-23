module

public import Lemmata.TspBounds.TspKit.PrismWalshCoefficients

@[expose] public section

namespace Lemmata.TspBounds

/-! The two unsigned and signed terms at the unbiased central switch.
The latter is extracted by differencing at central price zero. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset LocalTest Real
open scoped BigOperators
set_option maxHeartbeats 1300000

def D (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  (2 * normal i y)⁻¹ * Tensor.sample (Function.update y i 1) B d
def A (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  (4 * normal i y)⁻¹ * (Tensor.sample (Function.update y i 0) B d -
    Tensor.sample (Function.update y i 0) B (shift (delta i) d))
def R (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  A i y B d / D i y B d

lemma tiny_small : tiny ≤ 0.000001 := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 20
  rw [← Real.exp_nat_mul] at hh
  rw [tiny,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have hh' := hh.trans (Real.exp_le_exp.mpr (by norm_num : ((20:ℕ):ℝ)*1 ≤ 1000))
  linarith only [hh']

lemma sample_hat (y B s) : hat (Tensor.sample y B) s =
    (if s = zero then tiny else 0) + hat (fair y B) s := by
  unfold Tensor.sample
  rw [hat_add,const_hat]

lemma updated {y} (hy : ∀ j, allowed (y j)) (i : Fin 6) {x} (hx : allowed x) :
    ∀ j, allowed (Function.update y i x j) := by
  intro j
  by_cases h : j = i
  · subst j;simpa
  rw [Function.update_of_ne h]
  exact hy j

variable {y : Core ℝ} (hy : ∀ j, allowed (y j))
include hy
lemma normal_pos (i) : 0 < normal i y := zero_lt_one.trans_le (normal_ge hy i)
lemma D_pos {B} (hb : ∀ i, bounded (B i)) (i d) : 0 < D i y B d :=
  mul_pos (inv_pos.mpr (mul_pos (by norm_num) (normal_pos hy i)))
    (sample_pos (updated hy _ (by norm_num [allowed])) hb d)

lemma D_noncut (i B s) (h : cross i s = false) :
    hat (D i y B) s = (if s = zero then tiny/(2*normal i y) else 0) +
      basis i y B s * coeff i y s := by
  unfold D
  have he := expand hy i B s
  rw [mid,ite_eq_right (by simp [h])] at he
  rw [hat_mul,sample_hat,he]
  have := normal_pos hy i
  split <;> field_simp
  ring

theorem D_bound (i B s) : |hat (D i y B) s| ≤ high i s * |basis i y B s| := by
  cases h : cross i s
  · rw [D_noncut hy _ _ _ h]
    refine (abs_add_le _ _).trans ?_
    have he := mul_le_mul_of_nonneg_left (upper_bound hy i s h) (abs_nonneg (basis i y B s))
    rw [abs_mul]
    by_cases hz : s = zero
    · subst s
      have hh : tiny/(2*normal i y) ≤ 0.000001 := by
        rw [div_le_iff₀ (mul_pos (by norm_num) (normal_pos hy i))]
        linarith only [normal_ge hy i,tiny_small]
      have hp := div_nonneg tiny_pos.le (mul_pos (by norm_num : (0:ℝ)<2) (normal_pos hy i)).le
      simp only [ite_true,abs_of_nonneg hp,basis_zero,abs_one,one_mul,mul_one]
      linarith only [hh,upper_bound hy i zero h]
    rw [ite_eq_right hz,abs_zero,zero_add]
    linarith only [he,abs_nonneg (basis i y B s)]
  have hn : s ≠ zero := by rintro rfl;rw [cross_zero] at h;contradiction
  have he : hat (D i y B) s = 0 := by
    unfold D
    rw [hat_mul,sample_hat,fair_eq]
    simp [hn,fun q => core_zero (y := y) i s q h]
  rw [he,abs_zero]
  exact mul_nonneg (high_nn _ _) (abs_nonneg _)

lemma A_cut (i B s) (h : cross i s = true) :
    hat (A i y B) s = basis i y B s * coeff i y s := by
  unfold A
  have he := expand hy i B s
  rw [mid,ite_eq_left h] at he
  rw [hat_mul,hat_sub,translate,character_delta,h,sample_hat,he]
  have hn : s ≠ zero := by rintro rfl;rw [cross_zero] at h;contradiction
  have := normal_pos hy i
  rw [ite_eq_right hn]
  norm_num [Typical.spin]
  field_simp
  ring

theorem A_bound (i B j) :
    low i j * basis i y B (endpoint i j)^2 ≤
      basis i y B (endpoint i j) * hat (A i y B) (endpoint i j) := by
  rw [A_cut hy _ _ _ (cross_end i j)]
  exact (mul_le_mul_of_nonneg_right (lower_bound hy i j) (sq_nonneg _)).trans_eq (by ring)



lemma R_eq {B} (hb : ∀ i, bounded (B i)) (i d) :
    R i y B d = (Tensor.sample (Function.update y i 0) B d -
      Tensor.sample (Function.update y i 0) B (shift (delta i) d)) /
      (2*Tensor.sample (Function.update y i 1) B d) := by
  have hn := normal_pos hy i
  have hh := sample_pos (updated hy i (by norm_num [allowed] : allowed 1)) hb d
  unfold R A D
  field_simp
  ring

lemma R_mul {B} (hb : ∀ i, bounded (B i)) (i d) : R i y B d * D i y B d = A i y B d :=
  div_mul_cancel₀ _ (D_pos hy hb _ _).ne'

end Prism.Strata.Walsh
