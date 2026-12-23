module

public import Lemmata.TspBounds.TspKit.PrismRouteTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Conditional concentration of the public jump over all the lists.
Rounding is needed only in the short permutation alarm. -/
noncomputable section
namespace Prism.Strata.Link
open TspKit Finset TspCount Real
open Typical (Arc Inner index Route Switch)
open Weave (Name name_card)
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k n : ℕ}

def product (σ : Inner k) (v : Arc k → ℝ) :=
  ∏ j, price (pins σ v j false false) (pins σ v j false true)
    (pins σ v j true false) (pins σ v j true true)
def unrounded (σ : Inner k) (v : Arc k → ℝ) :=
  ∑ j, loss (pins σ v j false false) (pins σ v j false true)
    (pins σ v j true false) (pins σ v j true true)

lemma product_eq (σ : Inner k) {v : Arc k → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    product σ v = exp (-unrounded σ v) := by
  rw [unrounded,← sum_neg_distrib,exp_sum,product]
  refine prod_congr rfl fun j _ => ?_
  rw [loss,neg_neg]
  exact (exp_log (pos (hv _) (hv _) (hv _) (hv _))).symm

lemma reround (σ : Inner k) {v : Arc k → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    unrounded σ v ≤ logTest σ (bin ∘ v) + k*(3*eps) := by
  have he (j) := loss_round (hv (σ false (index k (j,false)))) (hv (σ false (index k (j,true))))
    (hv (σ true (index k (j,false)))) (hv (σ true (index k (j,true))))
  have hh := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

abbrev Marks (k n : ℕ) := Switch k n → ℝ
def localMarks (m : Marks k n) (i : Name n) (j : Arc k) := m (i,j)
def marked (m : Marks k n) (i : Name n) := bin ∘ localMarks m i
def penalty (σ : Route k n) (m : Marks k n) := ∑ i, unrounded (σ i) (localMarks m i)
def ratio (σ : Route k n) (m : Marks k n) := ∏ i, product (σ i) (localMarks m i)
def risk (σ : Route k n) (m : Marks k n) := ∏ i, alarm (σ i) (marked m i)
def budget (k n : ℕ) := (routeExtra k*exp (-RowTest.save)^k)^(3*n)

lemma ratio_eq (σ : Route k n) {m : Marks k n} (hm : ∀ i, |m i| ≤ 1) :
    ratio σ m = exp (-penalty σ m) := by
  rw [penalty,← sum_neg_distrib,exp_sum]
  exact prod_congr rfl fun i _ => product_eq _ (fun j => hm (i,j))

lemma risk_nn (σ : Route k n) (m : Marks k n) : 0 ≤ risk σ m := prod_nonneg fun _ _ => (exp_pos _).le
lemma risk_mean [NeZero k] (m : Marks k n) : (𝔼 σ, risk σ m) ≤ budget k n := by
  unfold risk
  rw [mean_prod (fun i a => alarm a (marked m i))]
  refine (prod_le_prod₀ (s := univ) (fun _ _ => expect_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => alarm_bound (marked m i))).trans_eq ?_
  rw [prod_const,card_univ,name_card]
  rfl

theorem risk_below {σ : Route k n} {m : Marks k n} (hm : ∀ i, |m i| ≤ 1)
    (hr : risk σ m < 1) :
    penalty σ m ≤ k*(∑ i, cost (read ∘ marked m i)) + k*(3*(n:ℝ))*(4*eps) := by
  simp only [risk,alarm,← exp_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    name_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hr
  have hh := neg_of_mul_neg_right (exp_lt_one_iff.mp hr) RowTest.heat_pos.le
  have he := sum_le_sum (s := univ) (fun i _ => reround (σ i) (v := localMarks m i)
    (fun j => hm (i,j)))
  rw [sum_add_distrib,sum_const,card_univ,name_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at he
  unfold penalty
  unfold marked at *
  norm_num [RowTest.tol,eps] at hh ⊢
  unfold eps at he
  linarith only [hh,he]



def diff (p : Plan) (w : Name n → Scalar.Label) (m : Marks k n) :=
  ∑ i, Histogram.distance (marked m i) (p.reference w (w i))

theorem penalty_le [NeZero k] [NeZero n] {p : Plan} {w : Name n → Scalar.Label} (h : p.Ready w)
    {σ : Route k n} {m : Marks k n} (hm : ∀ i, |m i| ≤ 1) (hr : risk σ m < 1)
    (ht : diff p w m ≤ 3*(n:ℝ)*eps) :
    penalty σ m ≤ k*(∑ i, p.junction (w i)) + k*(3*(n:ℝ))*(12*eps) := by
  have he (i) := (cost_compare (marked m i) (p.reference w (w i))).trans
    (add_le_add (h.rounded (w i)) le_rfl)
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,← mul_sum] at hh
  unfold diff at ht
  have hu := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)
  have hv := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)
  linarith only [hu,hv,risk_below hm hr]

end Prism.Strata.Link
