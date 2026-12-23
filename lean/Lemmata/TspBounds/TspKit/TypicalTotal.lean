module

public import Lemmata.TspBounds.TspKit.TypicalRows

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The global weighted count factors back into list estimates after
averaging the check assignment with the tilt included. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color Name name_card)
variable {k n : ℕ}

def productWeight (σ : Route k n) (r : Inputs k n) (x : Shorts k n) (p : Longs k n) :=
  ∏ i, weight (σ i) (r i) (x i) (p i)

def volume (w : Wiring k n) (σ : Route k n) (r : Inputs k n) :=
  ∑ x, ∑ p, productWeight σ r x p * rows w r p

def Z (w : Wiring k n) (σ : Route k n) (t : Twists k n) :=
  volume w σ (blocks k n t)

def budget (k n : ℕ) := rate k n * (loss k * top^k)^(3*n)

lemma productWeight_nn (σ : Route k n) (r : Inputs k n) (x : Shorts k n) (p : Longs k n) :
    0 ≤ productWeight σ r x p := prod_nonneg fun _ _ => weight_nn _ _ _ _

lemma term_nn (w : Wiring k n) (σ : Route k n) (r : Inputs k n)
    (x : Shorts k n) (p : Longs k n) :
    0 ≤ productWeight σ r x p * rows w r p :=
  mul_nonneg (productWeight_nn _ _ _ _) (productRows_nn _)

lemma Z_nn (w : Wiring k n) (σ : Route k n) (t : Twists k n) : 0 ≤ Z w σ t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nn _ _ _ _ _

lemma volume_up [NeZero k] [NeZero n] (σ : Route k n) (r : Inputs k n) :
    (𝔼 w, volume w σ r) ≤ rate k n * ∏ i, listSum (σ i) (r i) := by
  simp only [volume,expect_sum_comm,← mul_expect]
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum (fun p _ =>
    mul_le_mul_of_nonneg_left (rows_up r p) (productWeight_nn σ r x p)))) (le_of_eq ?_)
  rw [show (∏ i, listSum (σ i) (r i)) = _ from Fintype.prod_sum
    (fun i x => ∑ p, part (σ i) (r i) x p)]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (fun i => part (σ i) (r i) (x i)),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [productWeight,part,prod_mul_distrib]
  ring

lemma average_up [NeZero k] [NeZero n] :
    (𝔼 w : Wiring k n, 𝔼 σ, 𝔼 t, Z w σ t) ≤ budget k n := by
  have he (w : Wiring k n) (σ : Route k n) :
      (𝔼 t, Z w σ t) = 𝔼 r, volume w σ r :=
    Fintype.expect_equiv (blocks k n) _ _ fun _ => rfl
  simp_rw [he]
  rw [expect_comm]
  have hσ (σ : Route k n) :
      (𝔼 w, 𝔼 r, volume w σ r) ≤ rate k n * ∏ i, 𝔼 r, listSum (σ i) r := by
    rw [expect_comm]
    refine le_trans (expect_le_expect (fun r _ => volume_up σ r)) ?_
    rw [← mul_expect,mean_prod (fun i r => listSum (σ i) r)]
  refine le_trans (expect_le_expect fun σ _ => hσ σ) ?_
  rw [← mul_expect,mean_prod (fun (_ : Name n) a => 𝔼 r, listSum a r),prod_const,card_univ,name_card]
  have hp (s : Inner k) (r : Twist k) : 0 ≤ listSum s r :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _ _ _) (exp_pos _).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => hp _ _)
    (one_list (Nat.pos_of_ne_zero (NeZero.ne k))) _) (rate_pos _ _).le

end Typical
