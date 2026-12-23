module

public import Lemmata.TspBounds.TspKit.PrismJointPrice
public import Lemmata.TspBounds.TspKit.PrismBias

@[expose] public section

namespace Lemmata.TspBounds

/-! A common charge at the third contact covers simultaneous large
biases on two contacts, including zero conditional probabilities. -/
noncomputable section
namespace Prism.Tensor.Joint
open Real Finset TspCount LocalTest
open Weave (Color)
open Typical (spin)
open Scalar (Label)
set_option maxHeartbeats 1300000
variable {W : Mask → ℝ} {w r : ℝ}

theorem absorb_mask (hr : 0 ≤ r) (hn : ∀ p, 0 ≤ W p) (h : Balanced W)
    (hj : ∀ x, constraint W (contact x)) (hw : |w| = 1)
    (ht : ∀ p, W p ≠ 0 → w = ∏ i, spin (p i)) (m : Rim ℝ) :
    (∑ p, W p * ∏ i, (1+spin (p i)*m i)) ≤
      sums W * ∏ i, correction r (which i) (m i) := by
  simp only [Fin.prod_univ_three,fun p => expand_one p (ht p),sum_add_distrib,← sum_mul]
  have hs : 0 ≤ sums W := sum_nonneg fun _ _ => hn _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (product_lower (cor_one r (which 0) (m 0)) (cor_one r (which 1) (m 1))
      (cor_one r (which 2) (m 2))) hs)
  have h0 := left_bound hr hs h (hj false) (m 0)
  have h1 := left_bound hr hs h (hj true) (m 1)
  norm_num [contact] at h0 h1
  change sums W + moment W 0 * m 0 + moment W 1 * m 1 + moment W 2 * m 2 +
    moment W 0 * (w*m 1*m 2) + moment W 1 * (w*m 0*m 2) + moment W 2 * (w*m 0*m 1) +
    sums W * (w*m 0*m 1*m 2) ≤ _
  norm_num only [correction,linear,which,show (0:Color) ≠ 2 by decide,
    show (1:Color) ≠ 2 by decide,decide_false,decide_true,ite_true,Bool.false_eq_true,ite_false]
  linear_combination h0+h1+last_bound hr hs h (m 2) +
    mixed_bound hs h hw 0 (m 1) (m 2) + mixed_bound hs h hw 1 (m 0) (m 2) +
    mixed_bound hs h hw 2 (m 0) (m 1) + triple_bound hs hw (m 0) (m 1) (m 2)

def adjusted (r : ℝ) (e : Bool) (v : Label) (h : Bool) :=
  a v h * correction r e (mu v h)
def charge (r : ℝ) (e : Bool) (v : Label) :=
  (adjusted r e v false + adjusted r e v true)/2
def bias (r : ℝ) (e : Bool) (v : Label) :=
  (adjusted r e v false - adjusted r e v true)/(2*charge r e v)
def common (r : ℝ) (v : Label) := min |bias r false v| |bias r true v|

lemma increased (r e) (v : Label) (h) : a v h ≤ adjusted r e v h :=
  le_mul_of_one_le_right (a_nn v h) (cor_one r e _)
lemma adjusted_nn (r e) (v : Label) (h) : 0 ≤ adjusted r e v h :=
  (a_nn v h).trans (increased r e v h)
lemma charge_one (r e) (v : Label) : 1 ≤ charge r e v := by
  have hh : a v false+a v true = 2 := by norm_num [a,spin];ring
  rw [charge]
  linarith only [hh,increased r e v false,increased r e v true]
lemma charge_pos (r e) (v : Label) : 0 < charge r e v := one_pos.trans_le (charge_one r e v)
lemma bias_ok (r e) (v : Label) : bounded (bias r e v) := by
  have hh : 0 < 2*charge r e v := mul_pos (by norm_num) (charge_pos r e v)
  rw [bounded,bias,le_div_iff₀ hh,div_le_iff₀ hh,charge]
  constructor <;> linarith only [adjusted_nn r e v false,adjusted_nn r e v true]
lemma common_le (r) (v : Label) (i : Color) : common r v ≤ |bias r (which i) v| := by
  unfold common
  cases which i
  · exact min_le_left _ _
  exact min_le_right _ _
lemma common_nn (r) (v : Label) : 0 ≤ common r v := le_min (abs_nonneg _) (abs_nonneg _)
lemma common_ok (r) (v : Label) : bounded (common r v) :=
  ⟨le_trans (by norm_num) (common_nn _ _),
    (common_le r v 0).trans (abs_le.mpr (bias_ok r _ _))⟩

lemma paid (r e) (v : Label) (h) :
    a v h/4 * correction r e (mu v h) = charge r e v * density (bias r e v) h := by
  have hc := charge_pos r e v
  have hh : a v h/4 * correction r e (mu v h) = adjusted r e v h/4 := by rw [adjusted];ring
  rw [hh,density,bias]
  field_simp
  cases h <;> norm_num [spin,charge] <;> ring

end Prism.Tensor.Joint
