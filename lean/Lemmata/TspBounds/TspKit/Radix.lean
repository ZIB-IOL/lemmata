module

public import Lemmata.TspBounds.TspKit.LogChord

@[expose] public section

namespace Lemmata.TspBounds

/-! Extract a coefficient from a packed natural number. Several
items are allowed to contribute to the same digit. -/
namespace TspKit.Radix
open Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {I : Type} [Fintype I] {B : ℕ}

def collect (B : ℕ) (u w : I → ℕ) := ∑ i, w i * B^(u i)
def digit (B k n : ℕ) := n / B^k % B

lemma single (k u w B : ℕ) :
    w * B^u = (if u < k then w*B^u else 0) +
      (if u = k then w else 0)*B^k +
      (if k < u then w*B^(u-(k+1)) else 0)*(B*B^k) := by
  rcases lt_trichotomy u k with h|h|h
  · simp [h,ne_of_lt h,not_lt.mpr h.le]
  · simp [h]
  simp only [not_lt.mpr h.le,ite_false,(ne_of_gt h),zero_mul,zero_add,h,ite_true]
  rw [← pow_succ',mul_assoc,← pow_add,Nat.sub_add_cancel h]

lemma lower (hb : 0 < B) (k : ℕ) (u w : I → ℕ) (h : ∑ i, w i < B) :
    (∑ i, if u i < k then w i * B^(u i) else 0) < B^k := by
  cases k
  · simp
  rename_i k
  have he (i) : (if u i < k+1 then w i * B^(u i) else 0) ≤ w i * B^k := by
    split
    next hi => exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.le_of_lt_succ hi))
    exact Nat.zero_le _
  exact (sum_le_sum (fun i _ => he i)).trans_lt (by
    rw [← sum_mul,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right h (pow_pos hb k))

theorem unpack (hb : 0 < B) (k : ℕ) (u w : I → ℕ) (h : ∑ i, w i < B) :
    digit B k (collect B u w) = ∑ i, if u i = k then w i else 0 := by
  have ht : (∑ i, if u i = k then w i else 0) < B :=
    lt_of_le_of_lt (sum_le_sum fun i _ => by split;exact le_rfl;exact Nat.zero_le _) h
  rw [digit,collect]
  have he := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => single k (u i) (w i) B)
  rw [he,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← mul_assoc,
    Nat.add_mul_div_right _ _ (pow_pos hb k),Nat.add_mul_div_right _ _ (pow_pos hb k),
    Nat.div_eq_of_lt (lower hb k u w h),zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]

end TspKit.Radix
