module

public import Lemmata.TspBounds.TspKit.PrismCharacterBits
public import Lemmata.TspBounds.TspKit.PrismClip

@[expose] public section

namespace Lemmata.TspBounds

/-! Transforming the exact tensor. On a crossing edge a mixed pair
vanishes, while an equal pair contributes the normalized difference.
The remaining exterior factors are the signed shifted means. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

lemma hat_sum {I : Type} [Fintype I] (f : I → Signs → ℝ) (s) :
    hat (fun d => ∑ i, f i d) s = ∑ i, hat (f i) s := by
  simp only [hat,mul_sum,expect_sum_comm]
lemma hat_mul (a : ℝ) (f : Signs → ℝ) (s) :
    hat (fun d => a * f d) s = a * hat f s := by
  simp only [hat,mul_left_comm _ a,mul_expect]
lemma hat_add (f g : Signs → ℝ) (s) :
    hat (fun d => f d + g d) s = hat f s + hat g s := by
  simp only [hat,mul_add,expect_add_distrib]
lemma hat_sub (f g : Signs → ℝ) (s) :
    hat (fun d => f d - g d) s = hat f s - hat g s := by
  simp only [hat,mul_sub,expect_sub_distrib]

def Z (y : ℝ) := (1-y^2)/(1+y^2)
def side (y : ℝ) (c b : Bool) :=
  if c then (if b then 0 else Z y) else pick (Warp.X y) b
def core (y : Core ℝ) (s : Signs) (q : Word) :=
  ∏ j, side (y j) (cross j s) (q j)
def rim (B : Rim ℝ) (s : Signs) := ∏ j, pick (B j) (external j s)

lemma mix (y : ℝ) (c b : Bool) :
    ∑ k : Bool, (if b then y else if k then y^2 else 1) * oneBit c k =
      (1+y^2)*side y c b := by
  cases c <;> cases b <;>
    simp [side,oneBit,Typical.spin,pick,Z,Warp.X,TspKit.LogChord.inside] <;>
    field_simp <;> ring

lemma core_eq (y : Core ℝ) (s : Signs) (q : Word) :
    ∑ k : Word, monomial q k y * character s (action k) =
      Tensor.denominator y * core y s q := by
  simp only [monomial,character_action,← prod_mul_distrib]
  let f (i : Fin 6) (b : Bool) :=
    (if q i then y i else if b then y i ^ 2 else 1) * oneBit (cross i s) b
  rw [← Fintype.prod_sum f]
  simp only [f,mix,prod_mul_distrib,Tensor.denominator,core]

lemma rim_eq (B : Rim ℝ) (s : Signs) :
    ∑ h : Mask, lawH B h * character s (offset h) = (1/8)*rim B s := by
  have he (x c) : ∑ b : Bool, density x b * oneBit c b = 1/2*pick x c := by
    cases c <;> simp [density,oneBit,Typical.spin,pick] <;> ring
  simp only [lawH,character_offset,← prod_mul_distrib]
  let f (i : Weave.Color) (b : Bool) := density (B i) b * oneBit (external i s) b
  rw [← Fintype.prod_sum f]
  simp only [f,he,prod_mul_distrib,rim,prod_const,card_univ,Weave.Color,Fintype.card_fin]
  ring



def row (q : Word) (s : Signs) := ∑ p, hat (fun d => seed q d p) s

lemma entry_eq (y : Core ℝ) (s : Signs) (p : Mask) :
    hat (fun d => entry y d p) s = 16 * ∑ q, core y s q * hat (fun d => seed q d p) s := by
  simp only [recover_seed,recover,hat_mul,hat_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have he (k : Word) := translate (fun d => seed q d p) s (action k)
  simp only [he,← mul_assoc,← sum_mul]
  simp_rw [mul_assoc (16 / Tensor.denominator y) (monomial q _ y)]
  rw [← mul_sum,core_eq]
  have := Tensor.denominator_pos y
  field_simp

lemma total_eq (y : Core ℝ) (s : Signs) :
    hat (Tensor.total y) s = 16 * ∑ q, core y s q * row q s := by
  unfold Tensor.total
  rw [hat_sum]
  simp only [entry_eq,← mul_sum,row]
  rw [sum_comm]
  simp only [mul_sum]

theorem fair_eq (y : Core ℝ) (B : Rim ℝ) (s : Signs) :
    hat (fair y B) s = 2 * rim B s * ∑ q, core y s q * row q s := by
  unfold fair
  rw [hat_sum]
  simp only [hat_mul,translate,← mul_assoc,← sum_mul,rim_eq,total_eq]
  ring

end Prism.Strata.Walsh
