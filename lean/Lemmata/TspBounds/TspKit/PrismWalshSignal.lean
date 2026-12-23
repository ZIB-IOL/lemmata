module

public import Lemmata.TspBounds.TspKit.PrismWalshPopulation

@[expose] public section

namespace Lemmata.TspBounds

/-! A uniform prediction bound. We use a fixed scalar multiple of the
test vector to avoid dividing by its second moment. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L] (w : L → Label)

omit [Nonempty L] in
lemma test_sq (x : ℝ) :
    0 ≤ x^2 * (𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, response w i a b d ^ 2) -
      2*x * (𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, response w i a b d * predictor w i a b d) +
        (𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, predictor w i a b d ^ 2) := by
  simp only [mul_expect,← expect_sub_distrib,← expect_add_distrib]
  refine expect_nonneg fun i _ => expect_nonneg fun a _ => expect_nonneg fun b _ =>
    expect_nonneg fun d _ => ?_
  linarith only [sq_nonneg (x*response w i a b d - predictor w i a b d)]

theorem signal (h : Range w) :
    0.08 ≤ 𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, response w i a b d ^ 2 := by
  have hp := valP_pos w h
  have hh := test_sq w (12.5*valP w)
  have he := mul_le_mul_of_nonneg_left (first_mean w) hp.le
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hh,he,second_mean w,moments w h]

theorem fourth (h : Range w) :
    0.0064 ≤ 𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, response w i a b d ^ 4 := by
  have hh : 0 ≤ 𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, (response w i a b d ^ 4 -
      0.16*response w i a b d ^ 2 + 0.0064) := by
    refine expect_nonneg fun i _ => expect_nonneg fun a _ => expect_nonneg fun b _ =>
      expect_nonneg fun d _ => ?_
    linarith only [sq_nonneg (response w i a b d ^ 2 - 0.08)]
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at hh
  linarith only [hh,signal w h]

theorem cap_mean (h : Range w) (v : Label) :
    cap v ≤ 0.8*(𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, X v ^ 4 *
    (response w i a b d ^ 2 + 2*(1-X v ^ 2)*response w i a b d ^ 4)) := by
  have hx : X v ∈ Set.Icc (0:ℝ) 1 := Warp.X_range (price_ok v)
  have hn : 0 ≤ 1-X v ^ 2 :=
    sub_nonneg.mpr ((pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (one_pow _))
  simp only [cap,← mul_expect,expect_add_distrib]
  have he := mul_le_mul_of_nonneg_left (signal w h) (by positivity : 0 ≤ X v ^ 4)
  have hh := mul_le_mul_of_nonneg_left (fourth w h) (mul_nonneg
      (by positivity : 0 ≤ X v ^ 4) hn)
  linarith only [he,hh,mul_nonneg (by positivity : 0 ≤ X v ^ 4) hn]

end Prism.Strata.Walsh
