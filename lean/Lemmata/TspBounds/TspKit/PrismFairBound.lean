module

public import Lemmata.TspBounds.TspKit.PrismBias

@[expose] public section

namespace Lemmata.TspBounds

/-! The three conditional spin bounds suffice for a pointwise upper
bound by independent fair physical letters. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (spin)
open Weave (Color)
open Scalar (Label)
set_option maxHeartbeats 1300000
variable {y : Core ℝ}

def newBias (v : Rim Label) : Rim ℝ := fun i => bias (E i) (v i)
def charges (v : Rim Label) := ∏ i, charge (E i) (v i)
def lost (v : Rim Label) := ∑ i, log (charge (E i) (v i))

lemma new_ok (v : Rim Label) (i) : bounded (newBias v i) := bias_ok (nonneg i) _
lemma charges_one (v) : 1 ≤ charges v := by
  rw [charges,Fin.prod_univ_three]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (charge_one (nonneg _) _) (charge_one (nonneg _) _)) (charge_one (nonneg _) _)
lemma log_charges (v) : log (charges v) = lost v :=
  Real.log_prod (fun i _ => (charge_pos (nonneg i) (v i)).ne')

lemma external_price (h : Mask) (v : Rim Label) :
    (∏ i, a (v i) (h i)/4) * ∏ i, correction (E i) (mu (v i) (h i)) =
      charges v * lawH (newBias v) h := by
  rw [charges,lawH,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => paid (nonneg i) _ _

lemma absorb_entry (hb : Boundary) (hy : ∀ i, allowed (y i)) (h : Mask) (v : Rim Label)
    (d : Signs) :
    (∑ p : Mask, (∏ i, law v i (h i,p i)) * entry y d p) ≤
      charges v * (lawH (newBias v) h * total y d) := by
  let m (i) := mu (v i) (h i)
  let A := ∏ i, a (v i) (h i)/4
  have ha : 0 ≤ A := prod_nonneg fun _ _ => div_nonneg (a_nn _ _) (by norm_num)
  have he (p : Mask) : (∏ i, law v i (h i,p i)) * entry y d p =
      A * (entry y d p * ∏ i, (1+spin (p i)*m i)) := by
    simp only [law,density_paid,prod_mul_distrib,A,m]
    ring
  simp_rw [he,← mul_sum]
  have hh := absorb_mask (entry_nn (fun j => (hy j).1) d) (hb y hy d) (abs_omega d)
    (entry_support y d) m
  refine (mul_le_mul_of_nonneg_left hh ha).trans_eq ?_
  rw [← mul_assoc (charges v),← external_price]
  unfold m A sums total
  ring

lemma absorb_raw (hb : Boundary) (hy : ∀ i, allowed (y i)) (v : Rim Label) (d : Signs) :
    raw y (law v) d ≤ charges v * fair y (newBias v) d := by
  rw [fair,mul_sum]
  exact sum_le_sum fun h _ => absorb_entry hb hy h v _

lemma freq_ok (u : Core Label) (i) : allowed (freq u i) :=
  ⟨Saddle.y_nn (u i).valid.x0,Saddle.y_le (u i).valid.x0 (u i).valid.x1⟩

lemma log_le (hb : Boundary) (u : Core Label) (v : Rim Label) (d : Signs) :
    Scalar.logMass u v d ≤ lost v + log (sample (freq u) (newBias v) d) := by
  have hd : 0 ≤ raw (freq u) (law v) d := sum_nonneg fun h _ => sum_nonneg fun p _ =>
    mul_nonneg (prod_nonneg fun i _ => (v i).valid.nn _) (entry_nn (fun i => (freq_ok u i).1) _ _)
  have hg := sample_pos (freq_ok u) (new_ok v) d
  rw [Scalar.logMass,raw_eq,← log_charges,← log_mul (one_pos.trans_le (charges_one v)).ne' hg.ne']
  refine log_le_log (add_pos_of_pos_of_nonneg tiny_pos hd) ?_
  rw [sample,mul_add]
  exact add_le_add (le_mul_of_one_le_left tiny_pos.le (charges_one v))
    (absorb_raw hb (freq_ok u) v d)

end Prism.Tensor
