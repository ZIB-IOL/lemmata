module

public import Lemmata.TspBounds.TspKit.TypicalSpend

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Conditional on the short-bit histograms one can rescale the two
ends of every link reciprocally. The matching estimate is applied to
a nonnegative function supported on consistent pairs of histograms. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit.Shuffle
open scoped BigOperators Classical
open FixedHost.Rank (Cube)
open TspWeighted (Reading Vec)
variable {k : ℕ} {g h : ℝ} {W : Bool → Vec} {c : Vec}

def onPair (g h : ℝ) (x y : Short k) :=
  if ∃ σ, move σ x = y then spend g h x * bank y else 0
def upVec (W : Bool → Vec) (c : Vec) (i : Bool) : Vec := fun b => W i b * c b
def dnVec (W : Bool → Vec) (c : Vec) (i : Bool) : Vec := fun b => W i b / c b

lemma onPair_nn (g h : ℝ) (x y : Short k) :
    0 ≤ onPair g h x y := by unfold onPair; split; exact mul_nonneg (spend_nn _ _ _) (bank_nn _); exact le_rfl

lemma unchanged (c : Vec) (σ : Inner k) (x : Short k) :
    test (fun _ => c) (move σ x) = test (fun _ => c) x := by
  refine prod_congr rfl fun i _ => ?_
  exact Equiv.prod_comp (σ i) (fun j => c (x i j))

lemma cancel (hc : ∀ i, 0 < c i) (W : Bool → Vec) (σ : Inner k) (x : Short k) :
    test (dnVec W c) x * test (upVec W c) (move σ x) = test W x * test W (move σ x) := by
  have hh : test (fun _ => c) x ≠ 0 :=
    (prod_pos fun _ _ => prod_pos fun _ _ => hc _).ne'
  have hu (z : Short k) : test (upVec W c) z = test W z * test (fun _ => c) z := by
    simp only [test,coeff,upVec,prod_mul_distrib]
  have hd : test (dnVec W c) x = test W x / test (fun _ => c) x := by
    simp only [test,coeff,dnVec,prod_div_distrib]
  rw [hu,hd,unchanged]
  field_simp

lemma compare (hc : ∀ i, 0 < c i) (hw : ∀ i, UnitPair (W i))
    (hk : 0 < k) (g t h : ℝ) (x y : Short k) :
    onPair g h x y * (test W x * test W y) ≤
    price t h ^ k * ((line g t x * test (dnVec W c) x) * (bank y * test (upVec W c) y)) := by
  have hp : 0 ≤ test (dnVec W c) x :=
    prod_nonneg fun i _ => prod_nonneg fun _ _ => (div_pos ((hw i).pos _) (hc _)).le
  have hq : 0 ≤ test (upVec W c) y :=
    prod_nonneg fun i _ => prod_nonneg fun _ _ => (mul_pos ((hw i).pos _) (hc _)).le
  unfold onPair
  split
  next he =>
    obtain ⟨σ,rfl⟩ := he
    rw [← cancel hc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (spend_up g t h hk x) (bank_nn _)) (mul_nonneg hp hq)) ?_
    exact le_of_eq (by ring)
  rw [zero_mul]
  exact mul_nonneg (pow_nonneg (price_pos _ _).le _)
    (mul_nonneg (mul_nonneg (line_nn _ _ _) hp) (mul_nonneg (bank_nn _) hq))

lemma paired_up (H : Good g h) (hk : 0 < k) (W : Bool → Vec) (hw : ∀ i, UnitPair (W i)) :
    paired (onPair (k := k) g h) W ≤ top^k := by
  obtain ⟨c,t,hc,he⟩ := contraction H (hw false) (hw true)
  refine le_trans (sum_le_sum (s := univ) (fun x _ => sum_le_sum
    (s := univ) (fun y _ => compare hc hw hk g t h x y))) ?_
  simp only [← mul_sum,← sum_mul]
  rw [line_test,bank_test,pow_mul,← mul_pow,← mul_pow]
  have hnn : 0 ≤ price t h *
      (duo t (left g) (right g) (dnVec W c false false) (dnVec W c true false)
        (dnVec W c false true) (dnVec W c true true)^2 *
      fork (upVec W c false false) (upVec W c true false)
        (upVec W c false true) (upVec W c true true)) := by
    refine mul_nonneg (price_pos _ _).le (mul_nonneg (sq_nonneg _) ?_)
    have hh (i b) : 0 < upVec W c i b := mul_pos ((hw i).pos _) (hc _)
    unfold fork
    have := hh false false
    have := hh false true
    have := hh true false
    have := hh true true
    positivity
  apply pow_le_pow_left₀ hnn _ _
  refine le_trans (le_of_eq ?_) he
  unfold cost price upVec dnVec
  ring

theorem shuffle_bound (H : Good g h) (hk : 0 < k) :
    (𝔼 σ : Inner k, ∑ x, spend g h x * bank (move σ x)) ≤ (2*(k:ℝ)+1)^6 * top^k := by
  have ht := bound (onPair (k := k) g h) (onPair_nn _ _) (paired_up H hk)
  have he (σ : Inner k) (x : Short k) : onPair g h x (move σ x) =
      spend g h x * bank (move σ x) := ite_eq_left ⟨σ,rfl⟩
  simpa only [he,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using ht

end Typical
