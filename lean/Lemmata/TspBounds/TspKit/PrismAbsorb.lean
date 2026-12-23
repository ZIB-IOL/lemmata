module

public import Lemmata.TspBounds.TspKit.PrismMoments

@[expose] public section

namespace Lemmata.TspBounds

/-! A product bound for the three tilted physical coordinates.
Everything is homogeneous in the column mass. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (spin)
open Weave (Color)
set_option maxHeartbeats 1300000
variable {W : Mask → ℝ} {w : ℝ}

lemma cubic (x y z : ℝ) : 3*|x*y*z| ≤ |x|^3+|y|^3+|z|^3 := by
  rw [abs_mul,abs_mul]
  have h : 0 ≤ (|x|+|y|+|z|)*((|x|-|y|)^2+(|y|-|z|)^2+(|z|-|x|)^2) := by positivity
  linear_combination h/2

lemma linear_bound (h : Balanced W) (i : Color) (m : ℝ) :
    moment W i * m ≤ sums W * linear (E i) m := by
  have hn := h i
  have hs : 0 ≤ sums W := by
    have := nonneg i
    have hd : 0 < D := by norm_num [D]
    by_contra! hh
    linarith only [hn.1,hn.2,mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg hd this) hh]
  rcases le_total 0 m with hm|hm
  · have := mul_le_mul_of_nonneg_left (le_max_left (E i*m) (-D*m)) hs
    unfold linear
    linear_combination mul_le_mul_of_nonneg_right hn.2 hm + this
  have := mul_le_mul_of_nonneg_left (le_max_right (E i*m) (-D*m)) hs
  unfold linear
  linear_combination mul_le_mul_of_nonpos_right hn.1 hm + this

lemma mixed_bound (hs : 0 ≤ sums W) (h : Balanced W) (hw : |w| = 1) (i : Color) (x y : ℝ) :
    moment W i * (w*x*y) ≤ sums W * D * (x^2+y^2)/2 := by
  have he : |moment W i| ≤ sums W * D := by
    rw [abs_le]
    constructor
    · linarith only [(h i).1]
    linarith only [(h i).2,mul_le_mul_of_nonneg_right (below i) hs]
  have hg : |x| * |y| ≤ (x^2+y^2)/2 := by
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,hw,one_mul,div_eq_mul_inv]
  refine (mul_le_mul he hg (by positivity) (mul_nonneg hs Dpos)).trans_eq ?_
  ring

lemma triple_bound (hs : 0 ≤ sums W) (hw : |w| = 1) (x y z : ℝ) :
    sums W * (w*x*y*z) ≤ sums W * ((|x|^3+|y|^3+|z|^3)/3) := by
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hs
  rw [show w*x*y*z = w*(x*y*z) by ring,abs_mul,hw,one_mul]
  linarith only [cubic x y z]

lemma product_lower {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a+b+c-2 ≤ a*b*c := by
  have he := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have ht := mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ha hb)) (sub_nonneg.mpr hc)
  linarith only [he,ht]

lemma absorb (hn : ∀ p, 0 ≤ W p) (h : Balanced W) (hw : |w| = 1) (x y z : ℝ) :
    sums W + moment W 0 * x + moment W 1 * y + moment W 2 * z +
    moment W 0 * (w*y*z) + moment W 1 * (w*x*z) + moment W 2 * (w*x*y) +
    sums W * (w*x*y*z) ≤
    sums W * (correction (E 0) x * correction (E 1) y * correction (E 2) z) := by
  have hs : 0 ≤ sums W := sum_nonneg fun _ _ => hn _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (product_lower (correction_one (nonneg 0) x) (correction_one (nonneg 1) y)
      (correction_one (nonneg 2) z)) hs)
  unfold correction
  linear_combination linear_bound h 0 x + linear_bound h 1 y + linear_bound h 2 z +
    mixed_bound hs h hw 0 y z + mixed_bound hs h hw 1 x z + mixed_bound hs h hw 2 x y +
    triple_bound hs hw x y z



lemma expand_one (p : Mask) (hw : W p ≠ 0 → w = ∏ i, spin (p i)) (x y z : ℝ) :
    W p * ((1+spin (p 0)*x)*(1+spin (p 1)*y)*(1+spin (p 2)*z)) =
      W p + W p * spin (p 0) * x + W p * spin (p 1) * y + W p * spin (p 2) * z +
      W p * spin (p 0) * (w*y*z) + W p * spin (p 1) * (w*x*z) +
      W p * spin (p 2) * (w*x*y) + W p * (w*x*y*z) := by
  by_cases he : W p = 0
  · simp [he]
  rw [hw he,Fin.prod_univ_three]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> norm_num [spin] <;> ring

theorem absorb_mask (hn : ∀ p, 0 ≤ W p) (h : Balanced W) (hw : |w| = 1)
    (ht : ∀ p, W p ≠ 0 → w = ∏ i, spin (p i)) (m : Rim ℝ) :
    (∑ p, W p * ∏ i, (1+spin (p i)*m i)) ≤
      sums W * ∏ i, correction (E i) (m i) := by
  simp only [Fin.prod_univ_three,fun p => expand_one p (ht p),sum_add_distrib,← sum_mul]
  exact absorb hn h hw (m 0) (m 1) (m 2)

end Prism.Tensor
