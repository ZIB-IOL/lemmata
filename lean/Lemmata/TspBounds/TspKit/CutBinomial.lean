module

public import Lemmata.TspBounds.Common.Volume
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

namespace Lemmata.TspBounds

/-! Counting large cuts of a cubic configuration without entropy
functions. Removing one set of complete pairs and one small set of
singletons determines the original marked slot set. -/
noncomputable section
namespace TspKit.Cut
open Finset
variable {a b k n M R s t : ℕ}

lemma choose_up (hab : a ≤ b) (hb : b ≤ n/2) : n.choose a ≤ n.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih => exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left hb)

lemma product (n k a b : ℕ) :
    n.choose a * k.choose b ≤ (n+k).choose (a+b) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun z : ℕ × ℕ => n.choose z.1 * k.choose z.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (show (a,b).1+(a,b).2=a+b from rfl))

lemma double (hs : 2*s ≤ R) : 2^s ≤ R.choose s := by
  refine le_trans ?_ (Nat.choose_le_choose s hs)
  clear hs
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_le_mul_right 2 ih).trans (product (2*s) 2 s 1)

lemma triple (R s : ℕ) : (R.choose s)^3 ≤ (3*R).choose (3*s) := by
  rw [pow_succ,sq,show 3*R=R+R+R by omega,show 3*s=s+s+s by omega]
  exact (Nat.mul_le_mul_right _ (product R R s s)).trans (product (R+R) R (s+s) s)

lemma half (h : a ≤ M) :
    (M.choose (a/2))^2 ≤ (2*M).choose a := by
  let i := a/2
  have he : M.choose i ≤ M.choose (a-i) := by
    rcases le_or_gt (a-i) (M/2) with hx|hx
    · exact choose_up (by unfold i; omega) hx
    exact (Nat.choose_symm_of_eq_add (by unfold i; omega : M = i+(a-i))).le
  rw [sq,two_mul]
  exact le_trans (Nat.mul_le_mul_left _ he) ((product M M i (a-i)).trans_eq (by
    rw [Nat.add_sub_of_le (by unfold i; omega : i ≤ a)]))

lemma decay (h : 2*M = 3*R) (hs : 2*s ≤ R) (ht : 2*t ≤ s) :
    2^t * (R.choose s * M.choose (3*s/2)) ≤ (2*M).choose (3*s) := by
  have hh : (2^t * R.choose s)^2 ≤ (2*M).choose (3*s) := by
    rw [h,mul_pow,← pow_mul]
    refine le_trans ?_ (triple R s)
    rw [show (R.choose s)^3 = R.choose s * (R.choose s)^2 by ring]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t*2 ≤ s)).trans (double hs))
  have hd := half (by omega : 3*s ≤ M)
  rw [← mul_assoc]
  have hp := Nat.mul_le_mul hh hd
  rw [← mul_pow,← sq] at hp
  exact le_of_not_gt fun H => hp.not_gt (Nat.pow_lt_pow_left H (by decide))

end TspKit.Cut
