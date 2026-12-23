module

public import Lemmata.TspBounds.TspKit.PrismWalshValue

@[expose] public section

namespace Lemmata.TspBounds

/-! The two moment polynomials satisfy the needed inequality on the
entire label rectangle. The certificate uses the individual bounds and
all character products directly. -/
noncomputable section
namespace Prism.Strata.Walsh
open Finset TspKit.Homogeneous
open scoped BigOperators
set_option maxHeartbeats 1300000
namespace Polynomial
variable (w : Point)

lemma first_eq : first.val w = 6*10^30*P (X w) (Y w) (Z w) := by
  simp only [first,sumEdges_eq,sumTwo_eq,Box.val_mul,Box.val_num,monomial_eq,P,
    Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_ofNat]
  rw [← mul_div_assoc,show (6:ℝ)*10^30 = 10^30*6 by ring,mul_assoc, mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num)]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold low;ring

lemma second_eq : second.val w = 6*10^36*Q (X w) (Y w) (Z w) := by
  simp only [second,sumEdges_eq,sumTwo_eq,sumSigns_eq,cost,Box.val_add,Box.val_mul,Box.val_num,
    Nat.cast_mul,Nat.cast_pow,monomial_eq,Q,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    Nat.cast_ofNat]
  rw [← mul_div_assoc,show (6:ℝ)*10^36 = 10^36*6 by ring,mul_assoc, mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num)]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => by unfold high;ring

lemma estimate (h : UnitBox w) :
    0.064 * Q (X w) (Y w) (Z w) ≤ 0.8 * P (X w) (Y w) (Z w)^2 := by
  have hh := ordered h
  have h0 : value (X w) (Y w) (Z w) 0 (fun _ => false) = 1 := by simp [value,pick]
  have h1 : (12:Box).val w = (12:ℝ) := by change ((12:ℕ):ℝ) = _;norm_num
  have h2 : (25:Box).val w = (25:ℝ) := by change ((25:ℕ):ℝ) = _;norm_num
  simp only [left,right,Box.val_mul,Box.val_pow,h1,h2,monomial_eq,h0,first_eq,second_eq] at hh
  linarith only [hh]

end Polynomial

theorem moment {a b c : ℝ} (ha : a ∈ Set.Icc (0.405:ℝ) 1)
    (hb : b ∈ Set.Icc (0.29:ℝ) 0.46) (hc : c ∈ Set.Icc (0.29:ℝ) 0.46) :
    0.064*Q a b c ≤ 0.8*P a b c ^ 2 := by
  let w : Point := ((a-0.405)/0.595,(b-0.29)/0.17,(c-0.29)/0.17)
  have he : UnitBox w := by
    rcases ha with ⟨hl,hu⟩
    rcases hb with ⟨hk,hr⟩
    rcases hc with ⟨hs,ht⟩
    simp only [UnitBox,w,Set.mem_Icc]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> norm_num <;> linarith
  have h := Polynomial.estimate w he
  rw [show Polynomial.X w = a by unfold Polynomial.X;dsimp [w];ring,
      show Polynomial.Y w = b by unfold Polynomial.Y;dsimp [w];ring,
      show Polynomial.Z w = c by unfold Polynomial.Z;dsimp [w];ring] at h
  exact h

end Prism.Strata.Walsh
