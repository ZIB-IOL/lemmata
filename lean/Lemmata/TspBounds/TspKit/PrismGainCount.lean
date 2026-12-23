module

public import Lemmata.TspBounds.TspKit.PrismGainProbe
public import Lemmata.TspBounds.TspKit.PrismMixture

@[expose] public section

namespace Lemmata.TspBounds

/-! The exact cost of a tolerance in a packet average is the
number of packets per ordinary switch times the tolerance. -/
noncomputable section
namespace Prism.Gain
open TspKit Finset TspCount LocalTest Real
open scoped BigOperators
open Weave (name_card)
open Tensor.Pack.Quad (ListBound)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ} {a price : ℝ}

def Allows (price a : ℝ) :=
  price + a + 2/15*(offset + RowTest.save) ≤ 2/3*log 2

lemma saved [NeZero n] (h : ListBound price) (ha : Allows price a) (z : Kinds l n) :
    (mass (5*l) n:ℝ)*a + 4*(l:ℝ)*n*(Test.center probe z+offset) +
    ((mass (5*l) n:ℝ)*(𝔼 i, localTerm (z i))) +
    ((4*l*n:ℕ):ℝ)*(-5*log 2) ≤ ((4*l*n:ℕ):ℝ)*(-RowTest.save) := by
  have he := h (Scalar.label ∘ z)
  rw [Scalar.mean_label] at he
  simp only [Function.comp_apply,Scalar.fee_label] at he
  have hh : 0 ≤ (l:ℝ)*n := by positivity
  have hu := mul_le_mul_of_nonneg_left he hh
  have hv := mul_le_mul_of_nonneg_left ha hh
  unfold mass
  push_cast
  linarith only [hu,hv]

lemma weighted [NeZero n] (h : ListBound price) (ha : Allows price a) (z : Kinds l n) :
    (boost a l n * Prism.raise probe z) *
      (bulk z * (outerBulk z * (1/32:ℝ)^(4*l*n))) ≤ unitBudget l n := by
  rw [← mul_assoc (bulk z),all_lists,factor32,reprice,unitBudget,← exp_nat_mul]
  have ho : 0 < overhead l := lt_of_lt_of_le one_pos (overhead_one _)
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (saved h ha z)) (pow_nonneg ho.le (3*n))
  rw [exp_add,exp_add] at he
  convert he using 1
  ring

theorem count_le [NeZero l] [NeZero n] (h : ListBound price) (ha : Allows price a) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, boost a l n * count D probe σ y) ≤ totalBudget l n := by
  have he (D : Draw l n) (σ y) :
      boost a l n * count D probe σ y =
      ∑ z : Kinds l n, (boost a l n * Prism.raise probe z) * subtotal D probe z σ y := by
    simp only [count,mul_sum,mul_assoc]
  simp only [he,expect_sum_comm,← mul_expect]
  refine (sum_le_sum (fun z _ => (mul_le_mul_of_nonneg_left (subtotal_bound sound z)
    (mul_nonneg (boost_pos a l n).le (raise_pos probe z).le)).trans (weighted h ha z))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,name_card,Nat.cast_pow]
  rfl

end Prism.Gain
