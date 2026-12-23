module

public import Lemmata.TspBounds.TspKit.TypicalGlyph
public import Lemmata.TspBounds.TspKit.TypicalList

@[expose] public section

namespace Lemmata.TspBounds

/-! Convexity estimates for the row bound. Only the squared bias of
the residual is averaged across lists before taking a tangent. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open Weave (Color)
variable {I : Type} [Fintype I] [Nonempty I] {k : ℕ}

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*y^2*x-2*y^3 ≤ x^3 := by
  have ht := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+2*y by linarith)
  linear_combination ht

lemma lower_cube (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 i, f i)^3 ≤ 𝔼 i, (f i)^3 := by
  have h := expect_nonneg (s := univ) (fun i _ => hf i)
  have he := expect_le_expect (s := univ) (fun i _ => tangent (hf i) h)
  rw [expect_sub_distrib,← mul_expect,Fintype.expect_const] at he
  linear_combination he

lemma upper_cube (f g : I → ℝ) (hg : ∀ i, 0 ≤ g i) (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i)^3 ≤ 𝔼 i, (g i)^3 := by
  refine le_trans ?_ (lower_cube g hg)
  by_cases hh : 0 ≤ 𝔼 i, f i
  · exact pow_le_pow_left₀ hh (expect_le_expect fun i _ => h i) _
  exact le_trans (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (sq_nonneg (𝔼 i, f i))]
    : (𝔼 i, f i)^3 ≤ 0) (pow_nonneg (expect_nonneg fun i _ => hg i) _)

omit [Nonempty I] in
lemma triple (f : I → ℝ) :
    (𝔼 x : Color → I, ∏ i, f (x i)) = (𝔼 i, f i)^3 := by
  rw [mean_prod (fun (_ : Color) => f),prod_const,card_univ]
  simp [Color]

omit [Nonempty I] in
lemma penalty_mean (d b : I → ℝ) :
    (𝔼 x : Color → I, penalty (∏ i, d (x i)) (∏ i, b (x i))) =
      (𝔼 i, d i)^3 - (𝔼 i, (b i)^2)^3/2 + (𝔼 i, d i * (b i)^2)^3/2 := by
  simp only [penalty,expect_add_distrib,expect_sub_distrib,← expect_div,← prod_pow,← prod_mul_distrib]
  rw [triple,triple (fun i => (b i)^2),triple (fun i => d i*(b i)^2)]

lemma penalty_up (d b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    (𝔼 x : Color → I, penalty (∏ i, d (x i)) (∏ i, b (x i))) ≤
      lam^3+3/2*(𝔼 i, (|d i|^3-eta*(b i)^2)) := by
  have hd := upper_cube d (fun i => |d i|) (fun i => abs_nonneg _) (fun i => le_abs_self _)
  have hp := upper_cube (fun i => d i*(b i)^2) (fun i => |d i|) (fun i => abs_nonneg _) (fun i => by
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      (mul_le_of_le_one_right (abs_nonneg _) ?_)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb i))
  have hl := tangent (expect_nonneg (s := univ) (fun i _ => sq_nonneg (b i)))
    (by norm_num [lam] : 0 ≤ lam)
  rw [penalty_mean,expect_sub_distrib,← mul_expect,eta]
  linear_combination hd + hp/2 + hl/2

end Typical
