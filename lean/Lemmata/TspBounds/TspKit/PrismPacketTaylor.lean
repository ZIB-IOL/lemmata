module

public import Lemmata.TspBounds.TspKit.PrismPlanCredit

@[expose] public section

namespace Lemmata.TspBounds

/-! A pointwise exponential majorant for the six mark charges. -/
noncomputable section
namespace Prism.Strata.Tilt
open Tensor Real Finset
open Typical (Bits spin halfspin)
open scoped BigOperators
set_option maxHeartbeats 1300000

def small (r : Core ℝ) := ∀ i, |r i| ≤ 0.02432
def tax (r f : Core ℝ) := ∑ i, r i*f i
def multiplier (r : Core ℝ) (u : Tensor.Short) := exp (-tax r (halfspin ∘ u))

lemma spin_abs (b : Bits) : |halfspin b| ≤ 1 := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> norm_num [halfspin,spin]

lemma exp_quad {x : ℝ} (h : |x| ≤ 0.15) : exp x ≤ 1+x+0.53*x^2 := by
  have he := (abs_le.mp (Real.exp_bound (h.trans (by norm_num)) (by decide : 0 < 4))).2
  rw [Even.pow_abs (by decide : Even 4)] at he
  norm_num [sum_range_succ,Nat.factorial] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith only [he,mul_le_mul_of_nonneg_right hs (sq_nonneg x),
    mul_le_mul_of_nonneg_right (abs_le.mp h).2 (sq_nonneg x),sq_nonneg x]

variable {r f : Core ℝ}

lemma tax_abs (hr : small r) (hf : ∀ i, |f i| ≤ 1) : |tax r f| ≤ 0.15 := by
  have he (i) : |r i*f i| ≤ 0.02432 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf i)).trans (hr i)
  exact (abs_sum_le_sum_abs _ univ).trans ((sum_le_sum (s := univ) (fun i _ => he i)).trans
    (by norm_num))

lemma tax_sq (hf : ∀ i, |f i| ≤ 1) : tax r f ^ 2 ≤ 6*∑ i, r i ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ r f
  have hh : ∑ i, f i ^ 2 ≤ 6 := by
    have hu (i) := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_pow,mul_one,
      Nat.cast_ofNat] using sum_le_sum (s := univ) (fun i _ => hu i)
  rw [mul_comm (6:ℝ)]
  exact he.trans (mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _ => sq_nonneg _))

lemma majorant (hr : small r) (hf : ∀ i, |f i| ≤ 1) :
    exp (-tax r f) ≤ 1+3.18*(∑ i, r i^2)-tax r f := by
  have hh := exp_quad (x := -tax r f) (by rw [abs_neg];exact tax_abs hr hf)
  linarith only [hh,tax_sq (r := r) hf]

lemma extra (hr : small r) (u : Tensor.Short) : multiplier r u ≤ exp 1 := by
  apply exp_le_exp.mpr
  have hh := tax_abs hr (f := halfspin ∘ u) (fun _ => spin_abs _)
  linarith only [(abs_le.mp hh).1]

lemma dummy (hr : small r) (y : Core ℝ) :
    exp (-1) ≤ 1+3.18*(∑ i, r i^2)-tax r (Walsh.Z ∘ y) := by
  have he (i) : |(Walsh.Z ∘ y) i| ≤ 1 := by
    rw [Function.comp_apply,← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,Walsh.Z_sq]
    linarith only [sq_nonneg (Warp.X (y i))]
  refine le_trans (exp_le_exp.mpr ?_) (majorant hr he)
  linarith only [(abs_le.mp (tax_abs hr he)).2]

end Prism.Strata.Tilt
