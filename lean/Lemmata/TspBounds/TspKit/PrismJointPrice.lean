module

public import Lemmata.TspBounds.TspKit.PrismAbsorb
public import Lemmata.TspBounds.TspKit.PrismJointTest

@[expose] public section

namespace Lemmata.TspBounds

/-! The two possible linear prices at each contact account for the
common excess of the third spin. No division by a column mass. -/
noncomputable section
namespace Prism.Tensor.Joint
open Real Finset TspCount LocalTest
open Weave (Color)
set_option maxHeartbeats 1300000
variable {W : Mask → ℝ} {w r₀ : ℝ}

def leftPrice (r₀ m : ℝ) :=
  D*max (-m) 0 + max (0.008*max m 0) (r₀-0.064*max m 0)
def lastPrice (r₀ m : ℝ) :=
  D*max (-m) 0 + max 0 (D*max m 0-2*r₀)
def which (i : Color) : Bool := decide (i = 2)
def linear (r₀ : ℝ) (b : Bool) (x : ℝ) :=
  if b then lastPrice r₀ x else leftPrice r₀ x
def correction (r₀ : ℝ) (b : Bool) (x : ℝ) :=
  1+linear r₀ b x+D*x^2+|x|^3/3
def weight (W : Mask → ℝ) := max (moment W 2) 0 / D

lemma cor_one (r₀ b m) : 1 ≤ correction r₀ b m := by
  have hn : 0 ≤ linear r₀ b m := by
    cases b
    · exact add_nonneg (mul_nonneg Dpos (le_max_right _ _))
        (le_max_of_le_left (mul_nonneg (by norm_num) (le_max_right _ _)))
    exact add_nonneg (mul_nonneg Dpos (le_max_right _ _)) (le_max_left _ _)
  unfold correction
  linarith only [hn,mul_nonneg Dpos (sq_nonneg m),show 0 ≤ |m|^3 by positivity]

lemma wt_ok (hs : 0 ≤ sums W) (h : Balanced W) : 0 ≤ weight W ∧ weight W ≤ sums W := by
  have he : moment W 2 ≤ D*sums W := (h 2).2
  rw [weight,div_le_iff₀ (by norm_num [D] : 0 < D),mul_comm]
  exact ⟨div_nonneg (le_max_right _ _) Dpos,max_le he (mul_nonneg Dpos hs)⟩

lemma slope (hs : 0 ≤ sums W) (h : Balanced W) {i : Color} (hi : constraint W i) :
    moment W i ≤ 0.008*sums W - 0.072*weight W := by
  have hh := (wt_ok hs h).2
  unfold weight D at *
  rcases le_total (moment W 2) 0 with hz|hz
  · rw [max_eq_right hz];linarith only [hi.1]
  rw [max_eq_left hz] at hh ⊢
  norm_num at hh ⊢
  linarith only [hh,hi.2]

lemma left_bound (hl : 0 ≤ r₀) (hs : 0 ≤ sums W) (h : Balanced W)
    {i : Color} (hi : constraint W i) (x : ℝ) :
    moment W i*x + r₀*weight W ≤ sums W * leftPrice r₀ x := by
  obtain ⟨hw,hw'⟩ := wt_ok hs h
  unfold leftPrice
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right (neg_nonpos.mpr hx),max_eq_left hx,mul_zero,zero_add]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (0.008*x) (r₀-0.064*x)) (sub_nonneg.mpr hw')
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (0.008*x) (r₀-0.064*x)) hw
    linear_combination mul_le_mul_of_nonneg_right (slope hs h hi) hx + h1 + h2
  rw [max_eq_left (neg_nonneg.mpr hx),max_eq_right hx,mul_zero,mul_zero,sub_zero,max_eq_right hl]
  linear_combination mul_le_mul_of_nonpos_right (h i).1 hx + mul_le_mul_of_nonneg_left hw' hl

lemma last_bound (hl : 0 ≤ r₀) (hs : 0 ≤ sums W) (h : Balanced W) (x : ℝ) :
    moment W 2*x - 2*r₀*weight W ≤ sums W * lastPrice r₀ x := by
  obtain ⟨hw,hw'⟩ := wt_ok hs h
  unfold lastPrice
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right (neg_nonpos.mpr hx),max_eq_left hx,mul_zero,zero_add]
    have hp : moment W 2 ≤ D*weight W := by
      rw [weight,mul_div_cancel₀ _ (by norm_num [D] : D ≠ 0)]
      exact le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (0:ℝ) (D*x-2*r₀)) (sub_nonneg.mpr hw')
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (D*x-2*r₀)) hw
    linear_combination mul_le_mul_of_nonneg_right hp hx + h1 + h2
  rw [max_eq_left (neg_nonneg.mpr hx),max_eq_right hx,mul_zero,zero_sub,
    max_eq_left (neg_nonpos.mpr (by positivity)),add_zero]
  linear_combination mul_le_mul_of_nonpos_right (h 2).1 hx + 2*mul_nonneg hl hw

end Prism.Tensor.Joint
