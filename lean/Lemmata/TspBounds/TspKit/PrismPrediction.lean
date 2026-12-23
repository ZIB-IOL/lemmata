module

public import Lemmata.TspBounds.TspKit.PrismWalshRoles

@[expose] public section

namespace Lemmata.TspBounds

/-! Recover the squared response away from the unbiased central switch.
The first correction in the denominator yields the fourth-moment term. -/
noncomputable section
namespace Prism.Strata.Prediction
open Tensor Walsh
set_option maxHeartbeats 1600000

def part (a b c y : ℝ) := a + b*y + c*y^2
def mean (a b c y : ℝ) := (a-c*y^2) / part a b c y
def change (a b c y : ℝ) := (mean a b c y - mean c b a y)/2
def raw (a b c : ℝ) := (a-c)/(a+b+c)
def combine (a b c y : ℝ) := (a+c+b*Warp.X y)^2 - (Z y)^2*(a-c)^2
def carry (a b c y : ℝ) := Warp.X y * (b+(a+c)*Warp.X y)

variable {a b c y : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hy : allowed y)

lemma product (a b c y) : combine a b c y =
    4*part a b c y*part c b a y/(1+y^2)^2 := by
  unfold combine part Z Warp.X TspKit.LogChord.inside
  field_simp
  ring

include ha hb hc hy

lemma part_pos : 0 < part a b c y := by
  have := hy.1
  unfold part
  positivity

lemma mean_abs : |mean a b c y| ≤ 1 := by
  rw [mean,abs_le,le_div_iff₀ (part_pos ha hb hc hy),div_le_iff₀ (part_pos ha hb hc hy)]
  unfold part
  constructor <;> linarith only [ha,mul_nonneg hb hy.1,mul_nonneg hc.le (sq_nonneg y)]

lemma combine_pos : 0 < combine a b c y := by
  rw [product]
  have := part_pos ha hb hc hy
  have := part_pos hc hb ha hy
  positivity

lemma identity : change a b c y * combine a b c y = (a-c) * carry a b c y := by
  rw [product]
  have hp := part_pos ha hb hc hy
  have hq := part_pos hc hb ha hy
  unfold change mean carry Warp.X TspKit.LogChord.inside
  field_simp
  unfold part
  ring

omit ha hc in
lemma carry_ge : Warp.X y ^ 2 * (a+b+c) ≤ carry a b c y := by
  obtain ⟨hl,hu⟩ := Warp.X_range hy
  unfold carry
  linarith only [mul_nonneg hb (mul_nonneg hl (sub_nonneg.mpr hu))]

lemma denom_le : combine a b c y ≤
    (1-(1-Warp.X y ^ 2)*raw a b c ^ 2) * (a+b+c)^2 := by
  have h0 : 0 < a+b+c := by positivity
  have he : raw a b c ^ 2 * (a+b+c)^2 = (a-c)^2 := by
    rw [← mul_pow,raw,div_mul_cancel₀ _ h0.ne']
  have hu := Warp.X_range hy
  have hh : a+c+b*Warp.X y ≤ a+b+c := by linarith only [mul_le_mul_of_nonneg_left hu.2 hb]
  have hl := hu.1
  have hk := pow_le_pow_left₀ (by positivity) hh 2
  rw [combine,Z_sq,sub_mul 1 _ ((a+b+c)^2),one_mul,mul_assoc (1 - Warp.X y ^ 2),he]
  linarith only [hk]

lemma improve :
    Warp.X y ^ 2 * |raw a b c| ≤
      |change a b c y| * (1-(1-Warp.X y^2)*raw a b c ^ 2) := by
  have h0 : 0 < a+b+c := by positivity
  have hp : 0 ≤ carry a b c y := le_trans (by positivity) (carry_ge (a := a) (c := c) hb hy)
  have he := congrArg abs (identity ha hb hc hy)
  rw [abs_mul,abs_mul,abs_of_pos (combine_pos ha hb hc hy),abs_of_nonneg hp] at he
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h0)
  calc
    _ = |a-c| * (Warp.X y ^ 2*(a+b+c)) := by
      rw [raw,abs_div,abs_of_pos h0]
      field_simp
    _ ≤ |a-c| * carry a b c y := mul_le_mul_of_nonneg_left (carry_ge (a := a) (c := c) hb hy) (abs_nonneg _)
    _ = |change a b c y| * combine a b c y := he.symm
    _ ≤ _ := by
      rw [mul_assoc |change a b c y|]
      exact mul_le_mul_of_nonneg_left (denom_le ha hb hc hy) (abs_nonneg _)



omit ha hb hc hy in
lemma amplify {r d x : ℝ} (hx : 0 ≤ 1-x^2)
    (h : x^2 * |r| ≤ |d| * (1-(1-x^2)*r^2)) :
    x^4*(r^2+2*(1-x^2)*r^4) ≤ d^2 := by
  let t := (1-x^2)*r^2
  have ht : 0 ≤ t := mul_nonneg hx (sq_nonneg _)
  have he : x^2 * |r| + |d| * t ≤ |d| := by unfold t;linarith only [h]
  have hl : x^2 * |r| ≤ |d| := by linarith only [he,mul_nonneg (abs_nonneg d) ht]
  have hi : x^2 * |r| * (1+t) ≤ |d| := by
    linarith only [he,mul_le_mul_of_nonneg_right hl ht]
  have hh := pow_le_pow_left₀ (by positivity) hi 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs] at hh
  have hk := mul_nonneg (by positivity : 0 ≤ x^4*r^2) (sq_nonneg t)
  unfold t at hh hk
  linarith only [hh,hk]

theorem square :
    Warp.X y ^ 4 * (raw a b c ^ 2 + 2*(1-Warp.X y ^ 2)*raw a b c ^ 4) ≤
      change a b c y ^ 2 := by
  exact amplify (by rw [← Z_sq];exact sq_nonneg _) (improve ha hb hc hy)

end Prism.Strata.Prediction
