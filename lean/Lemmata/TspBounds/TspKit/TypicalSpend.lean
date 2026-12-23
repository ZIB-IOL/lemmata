module

public import Lemmata.TspBounds.TspKit.TypicalBank

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The second tilt varies with the two matching profiles. For a fixed
first tilt and any value of the second, the ordinary partition function
is bounded by a product of the single-switch means. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit.Shuffle
open scoped BigOperators
open FixedHost.Rank (Cube)
open TspWeighted (Reading Vec)
variable {k : ℕ}

def code (p : Long k) := ∑ j, halfspin (p j)
def remnant (r : Twist k) (p : Long k) : Long k := fun j => residue (r j) (p j)
def bias (p : Long k) := code p / (2*(k:ℝ))
def batch (x : Short k) (r : Twist k) (p : Long k) :=
  ∏ j, body (r j) (record (x false j) (x true j) (p j))
def debit (g h : ℝ) (r : Twist k) (p : Long k) :=
  2*(k:ℝ)*(g*bias p + h - eta*(bias (remnant r p))^2)
def spend (g h : ℝ) (x : Short k) :=
  𝔼 r, ∑ p, batch x r p * exp (debit g h r p)
def price (t h : ℝ) := fee t * (exp h)^2

lemma batch_nn (x : Short k) (r : Twist k) (p : Long k) :
    0 ≤ batch x r p := prod_nonneg fun _ _ => body_nn _ _

lemma spend_nn (g h : ℝ) (x : Short k) : 0 ≤ spend g h x :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (batch_nn _ _ _) (exp_pos _).le

lemma price_pos (t h : ℝ) : 0 < price t h := mul_pos (fee_pos t) (by positivity)

lemma clear (hk : 0 < k) (p : Long k) :
    2*(k:ℝ)*bias p = code p := mul_div_cancel₀ _ (by positivity)

lemma linearize (t x : ℝ) : -eta*x^2 ≤ t^2/(4*eta)-t*x := by
  have hh := eta_pos
  apply le_of_mul_le_mul_left _ (show 0 < 4*eta by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : 4*eta ≠ 0)]
  linear_combination sq_nonneg (2*eta*x-t)

lemma debit_up (g t h : ℝ) (hk : 0 < k) (r : Twist k) (p : Long k) :
    debit g h r p ≤ k*(t^2/(2*eta)+2*h) + ∑ j, adjust g t (r j) (p j) := by
  have he : (∑ j, adjust g t (r j) (p j)) = g*code p - t*code (remnant r p) := by
    simp only [adjust,sum_sub_distrib,← mul_sum,code,remnant]
  rw [he,← clear hk,← clear hk (remnant r p),debit]
  have he' : t^2/(2*eta)=2*(t^2/(4*eta)) := by ring
  rw [he']
  linear_combination 2*(k:ℝ)*(linearize t (bias (remnant r p)))

lemma spend_up (g t h : ℝ) (hk : 0 < k) (x : Short k) :
    spend g h x ≤ price t h ^ k * line g t x := by
  have he (r : Twist k) (p : Long k) :
      batch x r p * exp (debit g h r p) ≤
      price t h ^ k * ∏ j, letter g t (x false j) (x true j) (r j) (p j) := by
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (debit_up g t h hk r p))
      (batch_nn x r p)) ?_
    rw [exp_add,exp_nat_mul,exp_add,Real.exp_sum,two_mul h,exp_add]
    simp only [letter,prod_mul_distrib,batch,price,fee]
    exact le_of_eq (by ring)
  refine le_trans (expect_le_expect (fun r _ => sum_le_sum (fun p _ => he r p))) (le_of_eq ?_)
  simp only [← mul_sum,← mul_expect]
  congr 1
  have h₀ (r : Twist k) := Fintype.prod_sum
    (fun j p => letter g t (x false j) (x true j) (r j) p)
  simp_rw [← h₀]
  exact mean_prod (fun j a => ∑ p, letter g t (x false j) (x true j) a p)

end Typical
