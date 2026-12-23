module

public import Lemmata.TspBounds.TspKit.PrismPair

@[expose] public section

namespace Lemmata.TspBounds

/-! Entrywise nonnegativity and strictly positive diagonal for the
completed four-letter form at all short densities, including zero. -/
noncomputable section
namespace Prism.Pair
open TspKit Finset Real
open Typical (spin ceiling up taylor)
open Saddle (y y_nn)
set_option maxHeartbeats 1400000
variable {x : ℝ}

lemma lower_exp {t r : ℝ} (hr : 0 < r) (ht : |t| ≤ 32) (he : up t ≤ 1/r) :
    r ≤ exp (-t) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact (le_div_iff₀ hr).mp (ceiling ht he)

lemma constants : 0.118 ≤ k ∧ k ≤ 0.121 ∧ 0.052 ≤ z ∧ z ≤ 0.055 := by
  have ha : 0.117 ≤ exp (-2.140) := lower_exp (by norm_num) (by norm_num) (by norm_num [up,taylor])
  have hb : 0.055 ≤ exp (-2.886) := lower_exp (by norm_num) (by norm_num) (by norm_num [up,taylor])
  have hc : 0.004 ≤ exp (-5.352) := lower_exp (by norm_num) (by norm_num) (by norm_num [up,taylor])
  have hd : 0.061 ≤ exp (-2.792) := lower_exp (by norm_num) (by norm_num) (by norm_num [up,taylor])
  have ha' : exp (-2.140) ≤ 0.118 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hb' : exp (-2.886) ≤ 0.056 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hc' : exp (-5.352) ≤ 0.005 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hd' : exp (-2.792) ≤ 0.062 := ceiling (by norm_num) (by norm_num [up,taylor])
  unfold k z plus minus
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma A_pos (x : ℝ) : 0 < A x := by unfold A s; positivity
lemma B_pos (x : ℝ) : 0 < B x := by unfold B s; positivity
lemma C_nn (hx : 0 ≤ x) : 0 ≤ C x :=
  mul_nonneg (by linarith [constants.1]) (y_nn hx)
lemma D_nn (hx : 0 ≤ x) : 0 ≤ D x :=
  mul_nonneg (by linarith [constants.2.2.1]) (y_nn hx)
lemma s_pos : 0 < s := exp_pos _

lemma det_eq (x : ℝ) : det x = s*(1+y x^4)+(1+s^2-k^2)*y x^2 := by
  unfold det A B C; ring

lemma det_bound (x : ℝ) : 0.98*y x^2 < det x := by
  have hk : 1+s^2-k^2 ≥ 0.98 := by
    nlinarith [constants.1,constants.2.1,sq_nonneg s]
  rw [det_eq]
  have hh : 0 < s*(1+y x^4) := by have := s_pos;positivity
  linarith only [hh,mul_le_mul_of_nonneg_right hk (sq_nonneg (y x))]

lemma det_pos (x : ℝ) : 0 < det x := lt_of_le_of_lt (by positivity) (det_bound _)
lemma g_nn (x : ℝ) : 0 ≤ g x := div_nonneg (sq_nonneg _) (det_pos _).le
lemma g_small (x : ℝ) : g x ≤ 0.004 := by
  rw [g,div_le_iff₀ (det_pos _),D,mul_pow]
  have he : z^2 ≤ 0.004*0.98 := by nlinarith [constants.2.2.1,constants.2.2.2]
  linarith only [det_bound x,mul_le_mul_of_nonneg_right he (sq_nonneg (y x))]

lemma off (hx : 0 ≤ x) : 2*D x ≤ (1-g x)*C x := by
  have hk : 2*z ≤ (1-g x)*k := by
    nlinarith [constants.1,constants.2.2.2,g_small x]
  rw [D,C,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (y_nn hx)

theorem positive (hx : 0 ≤ x) : Balance.Positive (M x) := by
  have ha := A_pos x
  have hb := B_pos x
  have hc := C_nn hx
  have hd := D_nn hx
  have hh := off hx
  have ht := g_small x
  have hg := g_nn x
  constructor
  · rintro ⟨i,p⟩ ⟨j,q⟩
    cases i <;> cases j <;> cases p <;> cases q <;>
      norm_num [M,L,L',T,spin] <;> nlinarith
  · rintro ⟨i,p⟩
    cases i <;> cases p <;> norm_num [M,L,L',T,spin] <;> nlinarith
  rintro ⟨i,p⟩ ⟨j,q⟩
  cases i <;> cases j <;> simp [M,L,L',T] <;> ring_nf <;> simp



def diff (r : Letter → ℝ) (i : Bool) := (r (i,false)-r (i,true))/2
def avg (r : Letter → ℝ) (i : Bool) := (r (i,false)+r (i,true))/2

lemma ellipsoid (x u v : ℝ) : 0 ≤ A x*u^2 - 2*C x*u*v+B x*v^2 := by
  apply le_of_mul_le_mul_left _ (A_pos x)
  rw [mul_zero]
  have h := mul_nonneg (det_pos x).le (sq_nonneg v)
  unfold det at h
  linarith only [h,sq_nonneg (A x*u-C x*v)]

theorem dominates (x : ℝ) (r : Letter → ℝ) :
    Balance.form (K x) r ≤ Balance.form (M x) r := by
  have he : Balance.form (M x) r - Balance.form (K x) r =
      (1+g x)*(A x*(diff r false)^2-2*C x*diff r false*diff r true+B x*(diff r true)^2) := by
    simp only [Balance.form,Balance.act,Fintype.sum_prod_type,Fintype.sum_bool,K_table,M]
    norm_num [L,L',T,spin,diff]
    ring
  rw [← sub_nonneg,he]
  have := g_nn x
  exact mul_nonneg (by positivity) (ellipsoid _ _ _)

end Prism.Pair
