module

public import Lemmata.TspBounds.TspKit.PrismRoundingTest
public import Lemmata.TspBounds.TspKit.PrismPackedRim

@[expose] public section

namespace Lemmata.TspBounds

/-! Conversion from the integer tensor to a genuine upper bound on
each signed regularized sample. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Real Finset Radix LocalTest
open scoped BigOperators
open Typical (spin)
set_option maxHeartbeats 1300000
def Accurate (v : Signs → ℕ) := ∀ d, fits d (v d) = true

lemma minuscule : (scale:ℝ) * tiny ≤ 1 := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 38
  rw [← Real.exp_nat_mul] at hh
  rw [tiny,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul,scale,Nat.cast_pow,Nat.cast_ofNat]
  exact hh.trans (Real.exp_le_exp.mpr (by norm_num))

lemma extract_price {v} (h : Accurate v) (d) (s) :
    (scale:ℝ) * coeff d s + 4*(units:ℝ) ≤ 4*(units:ℝ)*seed v (s,d) := by
  have he := (Nat.cast_le (α := ℝ)).mpr (check_spec _ _ (h d) s)
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he

lemma internal_bound {v} (h : Accurate v) (x : WordT 6) (d : Signs) :
    (scale:ℝ)*(total (T ∘ x) d + 8*tiny) ≤ 64*eval x (seed v) d := by
  have hh := sum_le_sum (s := univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (extract_price h d s) (mon_nn x s))
  have hm (s : Powers) : mon x s * ((scale:ℝ)*coeff d s+4*units) =
      (scale:ℝ)*(mon x s*coeff d s)+(4*(units:ℝ))*mon x s := by ring
  have hg (s : Powers) : mon x s * (4*(units:ℝ)*seed v (s,d)) =
      (4*(units:ℝ))*(mon x s*seed v (s,d)) := by ring
  simp only [hm,hg,sum_add_distrib,← mul_sum] at hh
  have hb := mul_le_mul_of_nonneg_left (summed x d) (Nat.cast_nonneg (α := ℝ) scale)
  have hc : (scale:ℝ)*8*tiny ≤ 64*∑ s, mon x s := by
    linarith only [minuscule,mon_total x]
  apply le_of_mul_le_mul_left _ Tensor.scale_pos
  rw [eval]
  linear_combination hb + 16*hh + mul_le_mul_of_nonneg_left hc Tensor.scale_pos.le

lemma mass8 (B : Rim ℝ) : ∑ h : Mask, lawH B h = 1/8 := by
  rw [show (∑ h, lawH B h) = _ from (Fintype.prod_sum
    (fun i (b : Bool) => density (B i) b)).symm]
  simp only [Fin.prod_univ_three,Fintype.sum_bool,density,spin]
  norm_num
  ring

lemma exterior_bound (x : WordC) (h : Mask) :
    (outer:ℝ)^3 * (64*lawH (U ∘ x) h) ≤ ext x h := by
  have he := prod_le_prod₀ (s := univ)
    (fun i _ => mul_nonneg (Nat.cast_nonneg (α := ℝ) outer)
      (show 0 ≤ 1+spin (h i)*U (x i) from by
        have := density_nn (U_ok (x i)) (h i);unfold density at this;linarith))
    (fun i _ => weight_bound (x i) (h i))
  refine le_trans (le_of_eq ?_) (he.trans_eq (Nat.cast_prod _ _).symm)
  simp only [lawH,density,Function.comp_apply,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,
    show Fintype.card Weave.Color = 3 by simp [Weave.Color]]
  ring

lemma value_upper (x : WordT 6) (y : WordC) (g : Signs → ℕ)
    (h : ∀ d, (scale:ℝ)*(total (T ∘ x) d + 8*tiny) ≤ 64*g d) (d) :
    (2:ℝ)^107 * sample (T ∘ x) (U ∘ y) d ≤ value y g d := by
  have he : sample (T ∘ x) (U ∘ y) d = ∑ z : Mask, lawH (U ∘ y) z *
      (total (T ∘ x) (shift (offset z) d) + 8*tiny) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,mass8,sample,fair]
    ring
  rw [he,mul_sum,value_eq,Nat.cast_sum]
  refine sum_le_sum fun z _ => ?_
  rw [Nat.cast_mul]
  have hp := lawH_nn (B := U ∘ y) (fun _ => U_ok _) z
  have hh := mul_le_mul_of_nonneg_left (h (shift (offset z) d))
    (mul_nonneg (show (0:ℝ) ≤ (outer:ℝ)^3 by positivity) hp)
  have hi := mul_le_mul_of_nonneg_right (exterior_bound y z)
    (Nat.cast_nonneg (α := ℝ) (g (shift (offset z) d)))
  rw [show (2:ℝ)^107 = (outer:ℝ)^3*scale by norm_num [outer,scale]]
  linear_combination hh + hi

end Prism.Tensor.Pack
