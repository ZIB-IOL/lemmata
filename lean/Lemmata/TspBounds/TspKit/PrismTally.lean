module

public import Lemmata.TspBounds.TspKit.PrismSweepSpec

@[expose] public section

namespace Lemmata.TspBounds

/-! Reflection leaves an internal histogram invariant. Weight its two
orientations by 2 and 0, or by 1 and 1 on ties. The resulting integer
sum still bounds the original real expectation on the whole fiber. -/
namespace Prism.Tensor.Pack.Mirror
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 650000

def inside (m : ℕ) := univ.filter (fun x : WordT 6 => DigitWord.code 8 x = m)
def subtotal (m : ℕ) (j : J) := ∑ x ∈ inside m, votes x * amount (packed x) j

lemma weight_pair (r s : ℕ) :
    (bif Nat.ble r s then (bif Nat.beq r s then 1 else 2) else 0) +
    (bif Nat.ble s r then (bif Nat.beq s r then 1 else 2) else 0) = (2 : ℕ) := by
  rcases lt_trichotomy r s with h|h|h
  · have a := Nat.ble_eq.mpr h.le
    have b : Nat.ble s r = false := Bool.eq_false_iff.mpr (fun z => not_le.mpr h (Nat.ble_eq.mp z))
    have c : Nat.beq r s = false := Bool.eq_false_iff.mpr (fun z => h.ne (Nat.beq_eq.mp z))
    rw [a,b,c];rfl
  · subst s;rw [Nat.ble_eq.mpr le_rfl,Nat.beq_refl];rfl
  · have a := Nat.ble_eq.mpr h.le
    have b : Nat.ble r s = false := Bool.eq_false_iff.mpr (fun z => not_le.mpr h (Nat.ble_eq.mp z))
    have c : Nat.beq s r = false := Bool.eq_false_iff.mpr (fun z => h.ne (Nat.beq_eq.mp z))
    rw [a,b,c];rfl

lemma votes_pair (x : WordT 6) : votes x + votes (permT x) = 2 :=
  weight_pair (8*(x 1).val+(x 3).val) (8*(x 2).val+(x 4).val)

lemma same_code (x : WordT 6) : DigitWord.code 8 (permT x) = DigitWord.code 8 x :=
  Equiv.sum_comp edges (fun i => 8^(x i).val)

lemma flip_sum {M : Type} [AddCommMonoid M] (m) (f : WordT 6 → M) :
    ∑ x ∈ inside m, f (permT x) = ∑ x ∈ inside m, f x := by
  simp only [inside,sum_filter]
  symm
  rw [← Equiv.sum_comp permT]
  simp only [same_code]

lemma votes_sum (m) : ∑ x ∈ inside m, votes x = (inside m).card := by
  have he := sum_congr (rfl : inside m = inside m) (fun x _ => votes_pair x)
  rw [sum_add_distrib,flip_sum m votes,sum_const,smul_eq_mul] at he
  omega

lemma votes_real (x : WordT 6) : (votes x : ℝ) + votes (permT x) = 2 := by
  exact_mod_cast votes_pair x

lemma doubled (m) (f : WordT 6 → ℝ) :
    ∑ x ∈ inside m, (votes x : ℝ) * (f x + f (permT x)) =
      2 * ∑ x ∈ inside m, f x := by
  simp only [mul_add,sum_add_distrib]
  rw [← flip_sum m (fun x => (votes x : ℝ) * f (permT x))]
  simp only [flipT,← sum_add_distrib,← add_mul,votes_real,← mul_sum]

lemma total_price (m j) : ∑ x ∈ inside m, demand x j ≤ (subtotal m j : ℝ) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [← doubled m (fun x => demand x j),subtotal,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := demand_le x j
  rw [Nat.cast_mul,mul_left_comm,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) (by positivity)

end Prism.Tensor.Pack.Mirror
