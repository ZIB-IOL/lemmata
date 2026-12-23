module

public import Lemmata.TspBounds.TspKit.PrismShortShuffle

@[expose] public section

namespace Lemmata.TspBounds

/-! The marked shuffle bound per list, including the zero-price
boundary and the transfer of the quadratic saving to the short bits. -/
noncomputable section
namespace Prism.Strata.Short
open Finset TspCount Real
open Typical (Arc Inner Bits)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {k : ℕ} {x : ℝ} {m : Arc k → ℝ} {s : Typical.Short k}

def extra (k : ℕ) := (2*(k:ℝ)+1)^4
def unitCost (k : ℕ) (x : ℝ) := extra k * shortCost k x
def actual (s : Typical.Short k) (m) (σ : Inner k) :=
  bank (TspKit.Shuffle.move σ s) * Link.product σ m
def earned (s : Typical.Short k) (m) := k*(-0.468 * correlation s m^2)
def linear (s : Typical.Short k) (m) (r : ℝ) :=
  2*k*(r^2/0.936) - ∑ j, r*point s m j

lemma unit_pos (k x) : 0 < unitCost k x := mul_pos (by unfold extra;positivity) (shortCost_pos _ _)
lemma actual_nn (s : Typical.Short k) (hm : ∀ i, |m i| ≤ 1) (σ) : 0 ≤ actual s m σ := by
  rw [actual,Link.product_eq _ hm]
  exact mul_nonneg (bank_nn _) (exp_pos _).le

variable [NeZero k]
lemma gained (hs : low s) (hm : ∀ i, |m i| ≤ 1) (hx : 0 < x)
    (he : x = root (level s)) :
    (𝔼 σ, actual s m σ) ≤ unitCost k x * shortBill x s * exp (earned s m) := by
  have hh := two_pools (input_nn hx.le (s false) hm) (input_nn hx.le (s true) hm) positive
  have hc : Fintype.card Bits = 4 := by decide
  rw [hc] at hh
  change (𝔼 σ, ∏ i, activated x s m σ i) ≤ ((2*(k:ℝ)+1)^4)^2 * singlePrice x s m ^ k at hh
  have hu := pow_le_pow_left₀ (nonnegative hx.le s hm) (single_le hs hm hx he) k
  rw [mul_pow,← exp_nat_mul] at hu
  simp only [actual,restore hx,← mul_expect]
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    (shortBill_nn hx.le s)).trans_eq ?_
  unfold earned unitCost extra shortCost
  ring

lemma achieved (hs : low s) (hm : ∀ i, |m i| ≤ 1) (he : x = root (level s))
    (hz : x = 0 → ∀ i, m i = 0) :
    (𝔼 σ, actual s m σ) ≤ unitCost k x * shortBill x s * exp (earned s m) := by
  have hx : 0 ≤ x := he.symm ▸ (root_mem (level s)).1
  rcases hx.eq_or_lt with h|h
  · have hm0 := hz h.symm
    have hh (σ : Inner k) : Link.product σ m = 1 := by
      simp [Link.product,Link.pins,Link.price,Link.pair,hm0]
    have hc : correlation s m = 0 := by simp [correlation,point,hm0]
    simp only [actual,hh,mul_one,earned,hc,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero]
    rw [unitCost,mul_assoc]
    have hu : 1 ≤ extra k := one_le_pow₀ (by simp)
    rw [he]
    exact (short_bound s hs).trans (le_mul_of_one_le_left
      (mul_nonneg (shortCost_pos _ _).le (shortBill_nn (root_mem _).1 _)) hu)
  exact gained hs hm h he

lemma tangent (s : Typical.Short k) (m) (r : ℝ) : earned s m ≤ linear s m r := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : (∑ j, r*point s m j) = 2*k*r*correlation s m := by
    rw [correlation,Fintype.expect_eq_sum_div_card,Fintype.card_fin,← mul_sum]
    push_cast
    field_simp
  rw [earned,linear,he]
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (r-0.468*correlation s m))
  norm_num at hh ⊢
  linarith only [hh]

theorem bound_list (hs : low s) (hm : ∀ i, |m i| ≤ 1) (he : x = root (level s))
    (hz : x = 0 → ∀ i, m i = 0) (r : ℝ) :
    (𝔼 σ, actual s m σ) ≤ unitCost k x * shortBill x s * exp (linear s m r) :=
  (achieved hs hm he hz).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (tangent _ _ _))
    (mul_nonneg (unit_pos _ _).le (shortBill_nn (he.symm ▸ (root_mem (level s)).1) _)))

end Prism.Strata.Short
