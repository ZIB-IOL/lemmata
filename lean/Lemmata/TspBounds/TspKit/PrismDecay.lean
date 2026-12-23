module

public import Lemmata.TspBounds.TspKit.PrismRate

@[expose] public section

namespace Lemmata.TspBounds

/-! The choices of data, reversal bits and all codewords are paid
at the list scale. The two label histograms are paid at the scale of
the number of packets, with the list size already fixed. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest Real Filter
open scoped BigOperators
open Typical (Row Slot Contact Wiring Seat)
open Weave (Color Name name_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ}

def baseRate (l : ℕ) :=
  64*((Fintype.card (Kind l):ℝ)*overhead l)^3*exp (-RowTest.save)^(4*l)

lemma baseRate_nn (l : ℕ) : 0 ≤ baseRate l := by
  have ho : 0 < overhead l := lt_of_lt_of_le one_pos (overhead_one _)
  unfold baseRate; positivity

theorem large : ∀ᶠ l : ℕ in atTop, 0 < l ∧ baseRate l ≤ 1/64 := by
  have hs : 1 < exp RowTest.save ^ 4 :=
    one_lt_pow₀ (one_lt_exp_iff.mpr RowTest.save_pos) (by decide)
  filter_upwards [absorb_poly 10 (by norm_num) 51 hs,eventually_gt_atTop (0:ℕ)] with l h hl
  refine ⟨hl,?_⟩
  let A := 10*(l:ℝ)+1
  have ha : 2 ≤ A := by unfold A; linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]
  have hb : 4*(l:ℝ)+1 ≤ A := by unfold A;linarith
  have ht : 64*64 ≤ A^12 := (pow_le_pow_left₀ (by norm_num) ha 12).trans'
    (by norm_num : (64:ℝ)*64 ≤ 2^12)
  have hc : (Fintype.card (Kind l):ℝ)*overhead l ≤ A^13 := by
    rw [kind_card,overhead]
    push_cast
    rw [show 2*(5*(l:ℝ))=10*l by ring]
    calc
      _ ≤ A*A^4*(A^4*A^4) := by unfold A;gcongr
      _ = _ := by ring
  have ho : 0 < overhead l := lt_of_lt_of_le one_pos (overhead_one _)
  have he := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hc 3) (by positivity) (by positivity)
  rw [← pow_mul,← pow_add] at he
  have hu := he.trans h
  rw [baseRate,exp_neg,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),pow_mul]
  linarith only [hu]

lemma inflation_one (l n : ℕ) : 1 ≤ Test.inflation (Kind l) l n := by
  unfold Test.inflation Histogram.extra
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp; positivity)) (one_le_pow₀ (by simp; positivity))

lemma inflation_bound (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, Test.inflation (Kind l) l n ≤ 2^n := by
  let d := Fintype.card (Kind l)
  filter_upwards [absorb_poly (24*l) (by positivity) (d+d) (by norm_num : (1:ℝ)<2)]
    with n h
  refine le_trans ?_ h
  rw [pow_add,Test.inflation,Histogram.extra]
  unfold d
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  gcongr (?_ + 1)^_ * (?_ + 1)^_ <;> nlinarith [show 0 ≤ (l:ℝ)*n by positivity]

lemma rates (l n : ℕ) :
    2^(3*n)*(2^(3*n)*totalBudget l n) = baseRate l ^ n := by
  rw [totalBudget,unitBudget,baseRate,show (2:ℝ)^(3*n) = 8^n by rw [pow_mul];norm_num]
  rw [show (64:ℝ)=8*8 by norm_num]
  simp only [mul_pow,pow_mul]
  ring

lemma budget_le (l n : ℕ) :
    Test.budget (Kind l) l n + totalBudget l n ≤
      3 * Test.inflation (Kind l) l n * totalBudget l n := by
  let c := Test.inflation (Kind l) l n
  let b := (Fintype.card (Kind l):ℝ)^(3*n)*exp (-RowTest.save)^(4*l*n)
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 1 ≤ c := inflation_one _ _
  have hx : b ≤ totalBudget l n := by
    rw [totalBudget,unitBudget]
    unfold b
    gcongr
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (overhead_one l))
  have ha : Test.budget (Kind l) l n = 2*c*b := by unfold Test.budget c b;ring
  rw [ha]
  change 2*c*b + _ ≤ 3*c*_
  nlinarith only [mul_nonneg (by linarith : 0 ≤ c) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr hc) (hb.trans hx)]

lemma fast (hl : baseRate l ≤ 1/64) :
    ∀ᶠ n : ℕ in atTop,
      2^(3*n)*(2^(3*n)*(Test.budget (Kind l) l n + totalBudget l n)) < 1/8 := by
  filter_upwards [inflation_bound l,eventually_ge_atTop (1:ℕ)] with n hf hn
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (budget_le l n)
    (by positivity : 0 ≤ (2:ℝ)^(3*n))) (by positivity : 0 ≤ (2:ℝ)^(3*n))
  refine he.trans_lt ?_
  rw [mul_left_comm _ (3 * _),mul_left_comm _ (3 * _),rates,mul_assoc]
  have ha : 2 * baseRate l ≤ 1/32 := by linarith
  have hh := mul_le_mul_of_nonneg_right hf (pow_nonneg (baseRate_nn l) n)
  rw [← mul_pow] at hh
  have hu := (pow_le_pow_left₀ (mul_nonneg (by norm_num) (baseRate_nn l)) ha n).trans
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) hn)
  linarith only [hh,hu]

end Prism
