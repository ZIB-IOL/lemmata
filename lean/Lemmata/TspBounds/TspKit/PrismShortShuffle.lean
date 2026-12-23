module

public import Lemmata.TspBounds.TspKit.PrismShortMix

@[expose] public section

namespace Lemmata.TspBounds

/-! Restore the fixed activity of the ones in each short word after
using the four-letter permutation inequality. -/
noncomputable section
namespace Prism.Strata.Short
open TspKit Finset TspCount Real
open Typical (Arc Inner index panel)
open Saddle (y q)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {k : ℕ} {x : ℝ} {m : Arc k → ℝ}

def singlePrice (x : ℝ) (s : Typical.Short k) (m) :=
  single localPay (average x (s false) m) (average x (s false) m)
    (average x (s true) m) (average x (s true) m)
def activated (x : ℝ) (s : Typical.Short k) (m) (σ : Inner k) (i : Fin k) :=
  single localPay
    (side (input x (s false) m ∘ σ false) i false) (side (input x (s false) m ∘ σ false) i true)
    (side (input x (s true) m ∘ σ true) i false) (side (input x (s true) m ∘ σ true) i true)
def activePrice (x : ℝ) (s : Typical.Short k) (σ : Inner k) (i : Fin k) :=
  (bitRate x (s false (σ false (index k (i,false)))) *
   bitRate x (s false (σ false (index k (i,true))))) *
  (bitRate x (s true (σ true (index k (i,false)))) *
   bitRate x (s true (σ true (index k (i,true)))))

lemma restore_one (hx : 0 < x) (s : Typical.Short k) (m) (σ : Inner k) (i : Fin k) :
    activePrice x s σ i * activated x s m σ i =
      Prism.cap (panel (TspKit.Shuffle.move σ s) i) *
        Link.price (Link.pins σ m i false false) (Link.pins σ m i false true)
          (Link.pins σ m i true false) (Link.pins σ m i true true) := by
  simp only [activePrice,activated,side,Function.comp_apply]
  unfold input
  rw [scale_single]
  have cancel (i : Bool) (a : ℝ) : bitRate x i * (a / bitRate x i) = a :=
    mul_div_cancel₀ _ (rate_pos hx i).ne'
  simp only [cancel,single_unit]
  rfl

lemma paid_rates (x : ℝ) (s : Typical.Short k) (σ : Inner k) :
    ∏ i, activePrice x s σ i = shortBill x s := by
  have he (b) : (∏ i : Fin k, bitRate x (s b (σ b (index k (i,false)))) *
        bitRate x (s b (σ b (index k (i,true))))) = Histogram.power (bitRate x) (s b) := by
    rw [Histogram.power,← Equiv.prod_comp ((index k).trans (σ b)),Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ => by rw [Fintype.prod_bool,mul_comm];rfl
  rw [shortBill,← he,← he,← prod_mul_distrib]
  rfl

lemma restore (hx : 0 < x) (s : Typical.Short k) (m σ) :
    bank (TspKit.Shuffle.move σ s) * Link.product σ m =
      shortBill x s * ∏ i, activated x s m σ i := by
  rw [bank,Link.product,← prod_mul_distrib,← paid_rates x s σ,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (restore_one hx s m σ i).symm

lemma nonnegative (hx : 0 ≤ x) (s : Typical.Short k) (hm : ∀ i, |m i| ≤ 1) :
    0 ≤ singlePrice x s m := by
  have he (b z) : 0 ≤ average x (s b) m z := Histogram.column_nn (input_nn hx _ hm) _
  unfold singlePrice single
  exact sum_nonneg fun z _ => mul_nonneg (mul_nonneg (positive z) (mul_nonneg (he false z.1.1) (he false z.1.2)))
    (mul_nonneg (he true z.2.1) (he true z.2.2))

variable [NeZero k]
lemma single_le {s : Typical.Short k} (h : low s) (hm : ∀ i, |m i| ≤ 1)
    (hx : 0 < x) (he : x = root (level s)) :
    singlePrice x s m ≤ gross x * exp (-0.468 * correlation s m^2) := by
  have hf (b) : 0 ≤ plain (average x (s b) m) true :=
    add_nonneg (Histogram.column_nn (input_nn hx.le _ hm) _)
      (Histogram.column_nn (input_nn hx.le _ hm) _)
  have hc : plain (average x (s false) m) true + plain (average x (s true) m) true =
      2*(x*q x) := by
    apply mul_left_cancel₀ (y_pos hx).ne'
    have hh := pair_freq s h
    rw [← he,← Saddle.py] at hh
    have hu (b) := plain_eq hx (s b) m true
    simp only [bitRate,ite_true] at hu
    linarith only [hh,hu true,hu false]
  have hi := coefficient (he.symm ▸ root_mem (level s)) (hf false) (hf true) hc
    (signed (average x (s false) m) false) (signed (average x (s false) m) true)
    (signed (average x (s true) m) false) (signed (average x (s true) m) true)
    (by rw [charge_eq hx s];exact corr_sq _ hm)
  rw [charge_eq hx s,bound] at hi
  rw [singlePrice,paired,plain_zero hx,plain_zero hx]
  refine le_trans (le_of_eq ?_) (hi.trans (mul_le_mul_of_nonneg_left ?_ (gross_pos x).le))
  · unfold bill tax Saddle.J
    ring
  linarith only [add_one_le_exp (-0.468*correlation s m^2)]

end Prism.Strata.Short
