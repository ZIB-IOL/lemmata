module

public import Lemmata.TspBounds.TspKit.PrismJointAbsorb
public import Lemmata.TspBounds.TspKit.PrismJointBound
public import Lemmata.TspBounds.TspKit.PrismBoundary
public import Lemmata.TspBounds.TspKit.PrismCorrected

@[expose] public section

namespace Lemmata.TspBounds

/-! Restore the letter masses, reduce the absolute bias and then
average the joint price over the common law of the labels. -/
noncomputable section
namespace Prism.Tensor.Joint
open TspKit Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (spin)
open Weave (Color)
open Scalar (Label)
set_option maxHeartbeats 1300000
variable {y : Core ℝ} {r : ℝ}

def newBias (r : ℝ) (v : Rim Label) : Rim ℝ := fun i => bias r (which i) (v i)
def charges (r) (v : Rim Label) := ∏ i, charge r (which i) (v i)
def lost (r) (v : Rim Label) := ∑ i, log (charge r (which i) (v i))

lemma new_ok (r) (v : Rim Label) (i) : bounded (newBias r v i) := bias_ok r _ _
lemma charges_one (r v) : 1 ≤ charges r v := by
  rw [charges,Fin.prod_univ_three]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (charge_one _ _ _) (charge_one _ _ _)) (charge_one _ _ _)
lemma log_charges (r v) : log (charges r v) = lost r v :=
  Real.log_prod (fun i _ => (charge_pos r (which i) (v i)).ne')

lemma external_price (r) (h : Mask) (v : Rim Label) :
    (∏ i, a (v i) (h i)/4) * ∏ i, correction r (which i) (mu (v i) (h i)) =
      charges r v * lawH (newBias r v) h := by
  rw [charges,lawH,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => paid _ _ _ _

lemma absorb_entry (hr : 0 ≤ r) (hy : ∀ i, allowed (y i)) (h : Mask) (v : Rim Label)
    (d : Signs) :
    (∑ p : Mask, (∏ i, law v i (h i,p i)) * entry y d p) ≤
      charges r v * (lawH (newBias r v) h * total y d) := by
  let m (i) := mu (v i) (h i)
  let A := ∏ i, a (v i) (h i)/4
  have ha : 0 ≤ A := prod_nonneg fun _ _ => div_nonneg (a_nn _ _) (by norm_num)
  have he (p : Mask) : (∏ i, law v i (h i,p i)) * entry y d p =
      A * (entry y d p * ∏ i, (1+spin (p i)*m i)) := by
    simp only [law,density_paid,prod_mul_distrib,A,m]
    ring
  simp_rw [he,← mul_sum]
  have hh := absorb_mask hr (entry_nn (fun j => (hy j).1) d) (boundary y hy d)
    (bound y hy d) (abs_omega d) (entry_support y d) m
  refine (mul_le_mul_of_nonneg_left hh ha).trans_eq ?_
  rw [← mul_assoc (charges r v),← external_price]
  unfold m A sums total
  ring

lemma absorb_raw (hr : 0 ≤ r) (hy : ∀ i, allowed (y i)) (v : Rim Label) (d : Signs) :
    raw y (law v) d ≤ charges r v * fair y (newBias r v) d := by
  rw [fair,mul_sum]
  exact sum_le_sum fun h _ => absorb_entry hr hy h v _

lemma log_le (hr : 0 ≤ r) (u : Core Label) (v : Rim Label) (d : Signs) :
    Scalar.logMass u v d ≤ lost r v + log (sample (freq u) (newBias r v) d) := by
  have hd : 0 ≤ raw (freq u) (law v) d := sum_nonneg fun h _ => sum_nonneg fun p _ =>
    mul_nonneg (prod_nonneg fun i _ => (v i).valid.nn _) (entry_nn (fun i => (freq_ok u i).1) _ _)
  have hg := sample_pos (freq_ok u) (new_ok r v) d
  rw [Scalar.logMass,raw_eq,← log_charges,← log_mul (one_pos.trans_le (charges_one r v)).ne' hg.ne']
  refine log_le_log (add_pos_of_pos_of_nonneg tiny_pos hd) ?_
  rw [sample,mul_add]
  exact add_le_add (le_mul_of_one_le_left tiny_pos.le (charges_one r v))
    (absorb_raw hr (freq_ok u) v d)

lemma reduce (hr : 0 ≤ r) (u : Core Label) (v : Rim Label) :
    (𝔼 d, Scalar.logMass u v d) ≤ lost r v + score (freq u) (common r ∘ v) := by
  have he := expect_le_expect (s := univ) (fun d _ => log_le hr u v d)
  rw [expect_add_distrib,Fintype.expect_const] at he
  refine he.trans (add_le_add le_rfl (weaken (freq_ok u) (new_ok r v) (fun i => common_ok r _) ?_))
  intro i
  rw [Function.comp_apply,abs_of_nonneg (common_nn _ _)]
  exact common_le _ _ _

def debit (r) (v : Label) := ∑ i, log (charge r (which i) v)
def cost (r) (v : Label) := Scalar.fee v + 2/15*debit r v

variable {J : Type} [Fintype J] [Nonempty J]

lemma mean_lost (r) (w : J → Label) : (𝔼 b : Rim J, lost r (w ∘ b)) = 𝔼 j, debit r (w j) := by
  simp only [lost,debit,Function.comp_apply,expect_sum_comm]
  exact sum_congr rfl fun i _ => mean_at (fun j => log (charge r (which i) (w j))) i

theorem corrected (hr : 0 ≤ r) (w : J → Label) :
    (𝔼 j, Scalar.fee (w j)) + 2/15*Scalar.mean w ≤
      (𝔼 j, cost r (w j)) + 2/15*mean (price ∘ w) (common r ∘ w) := by
  have hh : Scalar.mean w ≤ (𝔼 j, debit r (w j)) + mean (price ∘ w) (common r ∘ w) := by
    refine (expect_le_expect (s := univ) (fun a _ => expect_le_expect (s := univ)
      (fun b _ => reduce hr (w ∘ a) (w ∘ b)))).trans_eq ?_
    simp only [expect_add_distrib,mean_lost,Fintype.expect_const]
    rfl
  simp only [cost,expect_add_distrib,← mul_expect]
  linarith only [hh]

end Prism.Tensor.Joint
