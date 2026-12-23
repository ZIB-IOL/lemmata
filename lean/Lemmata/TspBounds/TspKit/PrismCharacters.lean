module

public import Lemmata.TspBounds.TspKit.PrismWalshData

@[expose] public section

namespace Lemmata.TspBounds

/-! Walsh transforms on the five row signs. In the mixed Parseval
identity the second transform is translated by an arbitrary character. -/
noncomputable section
namespace Prism.Strata.Walsh
open Finset Tensor
open scoped BigOperators
open Typical (spin spin_mul spin_sq)
set_option maxHeartbeats 1300000
def zero : Signs := fun _ => false
def oneBit (s d : Bool) : ℝ := if s then spin d else 1
def character (s d : Signs) := ∏ j, oneBit (s j) (d j)
def hat (f : Signs → ℝ) (s : Signs) := 𝔼 d, character s d * f d

lemma bit_comm (s d) : oneBit s d = oneBit d s := by cases s <;> cases d <;> rfl
lemma bit_add (s d t) : oneBit s (d ^^ t) = oneBit s d * oneBit s t := by
  cases s <;> simp [oneBit,spin_mul]
lemma comm (s d) : character s d = character d s :=
  prod_congr rfl fun _ _ => bit_comm _ _
lemma mul (s d t) : character s (shift d t) = character s d * character s t := by
  simp only [character,shift,bit_add,prod_mul_distrib]
lemma add (s t d) : character (shift s t) d = character s d * character t d := by
  rw [comm,mul,comm d s,comm d t]
lemma trivial (d) : character zero d = 1 := by simp [character,oneBit,zero]
lemma self (s d) : character s d * character s d = 1 := by
  rw [← mul,show shift d d = zero by funext j;simp [shift,zero],comm,trivial]
lemma sign (s d) : character s d = 1 ∨ character s d = -1 := by
  have he : (character s d-1)*(character s d+1) = 0 := by linarith only [self s d]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr (by linarith only [h])

lemma sum_char (s : Signs) :
    (∑ d, character s d) = if s = zero then 32 else 0 := by
  rw [show (∑ d, character s d) = ∏ j, ∑ b, oneBit (s j) b from
    (Fintype.prod_sum (fun j b => oneBit (s j) b)).symm]
  by_cases h : s = zero
  · subst s;norm_num [oneBit,zero]
  have hn : ∃ j, s j = true := by
    by_contra! h'
    exact h (funext fun j => Bool.eq_false_iff.mpr (h' j))
  obtain ⟨j,hj⟩ := hn
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ j) (by simp [hj,oneBit,spin])

lemma size : Fintype.card Signs = 32 := by simp [Signs]

lemma shift_eq (s t : Signs) : shift s t = zero ↔ s = t := by
  constructor
  · intro h
    funext j
    have hh := congrFun h j
    unfold shift zero at hh
    cases hs : s j <;> cases ht : t j <;> simp_all
  rintro rfl
  funext j;simp [shift,zero]

lemma orthogonal (d e : Signs) :
    (∑ s, character s d * character s e) = if d = e then 32 else 0 := by
  simp_rw [← mul,comm _ (shift d e)]
  simp only [sum_char,shift_eq]

lemma inversion (f : Signs → ℝ) (d : Signs) :
    ∑ s, character s d * hat f s = f d := by
  simp only [hat,Fintype.expect_eq_sum_div_card,size,← mul_div_assoc,mul_sum,← sum_div,
    ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,orthogonal,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  push_cast
  ring

lemma translate (f : Signs → ℝ) (s t : Signs) :
    hat (fun d => f (shift t d)) s = character s t * hat f s := by
  unfold hat
  rw [Fintype.expect_equiv (changeSign t)
    (fun d => character s d * f (shift t d))
    (fun d => character s (shift t d) * f d)
    (by intro d;change _ = character s (shift t (shift t d)) * _;rw [shift_shift];rfl)]
  simp only [mul,mul_assoc,mul_expect]

lemma const_hat (r : ℝ) (s) :
    hat (fun _ => r) s = if s = zero then r else 0 := by
  rw [hat,Fintype.expect_eq_sum_div_card,size,← sum_mul,sum_char]
  split <;> push_cast <;> ring

lemma mixed (f g : Signs → ℝ) (t : Signs) :
    (𝔼 d, character t d * f d * g d) =
      ∑ s, hat f s * hat g (shift s t) := by
  have he (d) : character t d * f d * g d =
      ∑ s, hat f s * (character (shift s t) d * g d) := by
    conv_lhs => arg 1; arg 2; rw [← inversion f d]
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun s _ => by rw [add];ring
  simp only [he,hat,expect_sum_comm,mul_expect]

lemma parseval (f : Signs → ℝ) : (𝔼 d, f d ^ 2) = ∑ s, hat f s ^ 2 := by
  have h (s) : shift s zero = s := by funext j;simp [shift,zero]
  simpa only [trivial,one_mul,h,sq] using mixed f f zero

end Prism.Strata.Walsh
