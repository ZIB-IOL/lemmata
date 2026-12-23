module

public import Lemmata.TspBounds.TspKit.PrismPacketKernel

@[expose] public section

namespace Lemmata.TspBounds

/-! Bound a tilted packet by the original regularized sample times
an exponential. A single smaller dummy exp(-1001) suffices for every
label and sign choice. -/
noncomputable section
namespace Prism.Strata.Tilt
open Tensor Real Finset
open LocalTest (tiny tiny_pos)
open Scalar (Label)
open Typical (halfspin)
open scoped BigOperators
set_option maxHeartbeats 1300000

def payment (r y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  ∑ i, (-(r i * Prediction.z i y B d)+3.18 * r i^2)
def shifted (r y : Core ℝ) (v : Rim Label) (d : Signs) :=
  prefactor y r * Tensor.raw (move y r) (law v) d

variable {y r : Core ℝ} {B : Rim ℝ}
  (hy : ∀ i, allowed (y i)) (hb : ∀ j, bounded (B j)) (hr : small r)

include hy hb in
lemma payment_eq (r d) :
    Tensor.sample y B d * (1 + payment r y B d) =
      Tensor.sample y B d * (1 + 3.18*(∑ i, r i^2)) -
        ∑ i, r i * Prediction.signed i y B d := by
  have he (i) : Tensor.sample y B d * (r i * Prediction.z i y B d) =
      r i * Prediction.signed i y B d := by
    rw [Prediction.z,mul_left_comm,mul_div_cancel₀ _ (sample_pos hy hb d).ne']
  simp only [payment,sum_add_distrib,sum_neg_distrib,mul_add,mul_neg,mul_sum,he]
  ring

include hy hb hr in
lemma fair_bound (d) :
    tiny * exp (-1) + prefactor y r * fair (move y r) B d ≤
    Tensor.sample y B d * exp (payment r y B d) := by
  have ha := mul_le_mul_of_nonneg_left (dummy hr y) tiny_pos.le
  have hc := sum_le_sum (s := univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (majorant hr (f := halfspin ∘ u) (fun _ => spin_abs _))
      (kernel_nn hy hb d u))
  change (∑ u, kernel y B d u * multiplier r u) ≤ _ at hc
  rw [kernel_move] at hc
  refine (add_le_add ha hc).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (show 1+payment r y B d ≤ _ from by rw [add_comm];exact add_one_le_exp _)
    (sample_pos hy hb d).le)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,kernel_sum]
  rw [payment_eq hy hb,← direct,Tensor.sample]
  ring

include hy in
lemma shifted_nn (r v d) : 0 ≤ shifted r y v d :=
  mul_nonneg (prefactor_pos _ _).le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun i _ => (v i).valid.nn _)
      (entry_nn (fun j => mul_nonneg (hy j).1 (exp_pos (r j)).le) _ _))

include hy hr in
theorem log_bound {a : ℝ} (ha : 0 ≤ a) (v d) :
    log (tiny*exp (-1)+shifted r y v d) ≤
      Joint.lost a v + log (Tensor.sample y (Joint.newBias a v) d) +
        payment r y (Joint.newBias a v) d := by
  have ht := fair_bound hy (Joint.new_ok a v) hr d
  have hm := mul_le_mul_of_nonneg_left (absorb (y := move y r) ha
    (fun j => mul_nonneg (hy j).1 (exp_pos _).le) v d) (prefactor_pos y r).le
  have hp := one_pos.trans_le (Joint.charges_one a v)
  have he := mul_le_mul_of_nonneg_left ht hp.le
  have hn := le_mul_of_one_le_left (mul_nonneg tiny_pos.le (exp_pos (-1)).le)
    (Joint.charges_one a v)
  rw [← Joint.log_charges,← log_mul hp.ne' (sample_pos hy (Joint.new_ok a v) d).ne']
  apply (log_le_iff_le_exp (add_pos_of_pos_of_nonneg
    (mul_pos tiny_pos (exp_pos _)) (shifted_nn hy r v d))).mpr
  rw [exp_add,exp_log (mul_pos hp (sample_pos hy (Joint.new_ok a v) d))]
  unfold shifted
  linarith only [hm,he,hn]



lemma expand_shifted (r) (u : Core Label) (v : Rim Label) (d : Signs) :
    shifted r (freq u) v d =
    4^5*(∑ w : Face, 𝔼 t : Core Bool, ∑ x : Core Typical.Bits,
      if LocalTest.stamp t w = d then
       (∏ i, Scalar.v (v i) (w i))*
        (((∏ i, Scalar.u (u i) (x i))*multiplier r x)*LocalTest.best t x w)
      else 0) := by
  let y := freq u
  rw [← Equiv.sum_comp zip,Fintype.sum_prod_type,shifted,Tensor.raw,mul_sum,mul_sum]
  have hc : (Fintype.card Signals : ℝ) = 64 := by norm_num [Signals,Core]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hz : zip (h,p) = Tensor.face h p := rfl
  simp only [hz,Fintype.expect_eq_sum_div_card,hc,base_at,← mul_sum,entry]
  change _ = 4^5 * (((∏ i, law v i (h i,p i)) *
    ∑ t : Signals, ∑ x : Tensor.Short, Tensor.scale y x * multiplier r x *
      Tensor.base t x (shift (offset h) d) p)/64)
  simp only [moved,mul_assoc,← mul_sum,y]
  ring

end Prism.Strata.Tilt
