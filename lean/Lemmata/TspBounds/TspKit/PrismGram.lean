module

public import Lemmata.TspBounds.TspKit.PrismSquaresTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of an accepted entry comparison. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein FiniteCheck
open scoped BigOperators
set_option maxHeartbeats 1300000
def component (z i : ℕ) (l : Col) : ℝ := ((coord z l i:ℝ)-center)/S
def polarity (z : ℕ) (l : Col) : ℝ := if positive z l then 1 else -1
def pairing (z i j : ℕ) :=
  ∑ l : Col, polarity z l * component z i l * component z j l
def decodeBlock (v : ℕ) : ℝ := ((v:ℝ)-10*pad)/(10*Q)
def matrixError : ℝ := 1/10000000

lemma bounded_coord (z l i) : coord z l i ≤ 268435456 := by
  let v := Nat.shiftRight z (Nat.mul 28 (Nat.add (Nat.mul 13 l) i))
  change v &&& (2^28-1) ≤ 2^28
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (by decide : 0 < 2^28)).le

lemma other_eq (z j) (l : Col) :
    (other z l j:ℝ) - center = polarity z l * ((coord z l j:ℝ)-center) := by
  cases h : positive z l
  · simp only [other,polarity,h,Bool.cond_false,Bool.false_eq_true,ite_false,
      Nat.sub_eq,Nat.cast_sub (bounded_coord _ _ _),center]
    push_cast
    ring
  simp [other,polarity,h]

lemma atom (z i j) (l : Col) :
    (S:ℝ)^2 * (polarity z l * component z i l * component z j l) +
    center*((coord z l i:ℝ) + other z l j) =
    (center:ℝ)^2 + (coord z l i:ℝ)*other z l j := by
  have he := other_eq z j l
  unfold component
  have hs : (S:ℝ) ≠ 0 := by norm_num [S]
  field_simp
  linear_combination - ((coord z l i:ℝ) - center) * he

lemma gram_eq (z i j) :
    (S:ℝ)^2 * pairing z i j + center*((sampleSum z i:ℝ) + otherSum z j) =
    11*(center:ℝ)^2 + gram z i j := by
  have he := sum_congr (rfl : (univ : Finset Col) = univ) (fun l _ => atom z i j l)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at he
  simp only [pairing,sampleSum,otherSum,gram,add_eq,Nat.mul_eq,Nat.cast_sum,Nat.cast_mul]
  push_cast at he
  exact he

theorem entry_le {z i j a} (h : entryTest z i j a = true) :
    decodeBlock a ≤ pairing z i j + matrixError := by
  have hc : rho*a + 10*center*(sampleSum z i + otherSum z j) ≤
      110*center^2 + rho*10*pad + tol + 10*gram z i j := Nat.ble_eq.mp h
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc
  have he := gram_eq z i j
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hh
  norm_num only [decodeBlock,matrixError,S,Q,rho,pad,tol,center,Nat.cast_ofNat] at he hh ⊢
  linarith only [he,hh]

end Prism.Tensor.Pack.Quad
