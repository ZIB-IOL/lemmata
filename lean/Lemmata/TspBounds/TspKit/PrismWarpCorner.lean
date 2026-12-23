module

public import Lemmata.TspBounds.TspKit.PrismWarpFold

@[expose] public section

namespace Lemmata.TspBounds

/-! Every exterior field in [-15/17,15/17] gives a nonnegative mixture
of sign translations of the positive corner. -/
noncomputable section
namespace Prism.Warp.Basis
open TspKit Tensor Finset
open Typical (spin)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {y : Core ℝ} {B : Rim ℝ}

def mixBit (x : ℝ) (b : Bool) := (1+spin b*x*(17/15))/2
def mass (B : Rim ℝ) (k : Mask) := ∏ j, mixBit (B j) (k j)
def xor (k : Mask) : Equiv.Perm Mask :=
  Function.Involutive.toPerm (fun h : Mask => fun j => k j ^^ h j)
    (by intro h;funext j;simp)

lemma law_bit (x : ℝ) (b : Bool) :
    density x b = ∑ r : Bool, mixBit x r * density (15/17) (r ^^ b) := by
  rw [Fintype.sum_bool]
  cases b <;> norm_num [mixBit,density,spin] <;> ring

lemma law_mix (B : Rim ℝ) (p : Mask) :
    lawH B p = ∑ k, mass B k * lawH corner (xor k p) := by
  have he := Fintype.prod_sum (fun (j : Weave.Color) (r : Bool) =>
    mixBit (B j) r * density (15/17) (r ^^ p j))
  simp only [← law_bit,prod_mul_distrib] at he
  exact he

lemma xor_offset (k p : Mask) (d : Signs) :
    shift (offset (xor k p)) (shift (offset k) d) = shift (offset p) d := by
  have he : offset (xor k p) = shift (offset k) (offset p) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  funext j
  simp only [shift]
  cases offset k j <;> cases offset p j <;> cases d j <;> rfl

lemma fair_mix (y B d) :
    fair y B d = ∑ k, mass B k * fair y corner (shift (offset k) d) := by
  have he (k) : fair y corner (shift (offset k) d) =
      ∑ p, lawH corner (xor k p) * Tensor.total y (shift (offset p) d) := by
    rw [fair,← Equiv.sum_comp (xor k)]
    exact sum_congr rfl fun p _ => by rw [xor_offset]
  simp only [he]
  rw [fair]
  simp only [law_mix B,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

def AtCorner := ∀ y : Core ℝ, (∀ j, kept (y j)) → ∀ i d, Check y corner i d

theorem conditions_of (h : AtCorner) : Conditions := by
  intro y hy B hb i d
  have hm (k) : 0 ≤ mass B k := prod_nonneg fun j _ => by
    have hh := hb j
    cases k j <;> norm_num [mixBit,spin] <;> linarith only [hh.1,hh.2]
  have ht (k : Mask) := h y hy i (shift (offset k) d)
  simp only [Check,Good,shift_comm (delta i) (offset _)] at ht
  simp only [Check,Good,fair_mix _ B,mul_sum,← sum_add_distrib]
  constructor
  · exact sum_le_sum fun k _ => by
      rw [mul_left_comm (21:ℝ)]
      exact mul_le_mul_of_nonneg_left (ht k).1 (hm k)
  exact sum_le_sum fun k _ => by
    rw [mul_left_comm (2:ℝ),mul_left_comm (9:ℝ),← mul_add]
    exact mul_le_mul_of_nonneg_left (ht k).2 (hm k)

end Prism.Warp.Basis
