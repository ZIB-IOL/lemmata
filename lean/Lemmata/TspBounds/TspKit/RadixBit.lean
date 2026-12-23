module

public import Lemmata.TspBounds.TspKit.RadixCompare

@[expose] public section

namespace Lemmata.TspBounds

/-! Masking and shifting each packed slot, with explicit control of
overflow. Missing addresses are interpreted as zero. -/
namespace TspKit.Radix
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {u : I → ℕ} {w q : ℕ} {f g : I → ℕ}

lemma collect_bit (hu : Function.Injective u) (hf : ∑ i, f i < 2^w) (i : I) (k : ℕ)
    (hk : k < w) : (collect (2^w) u f).testBit (k+w*u i) = (f i).testBit k :=
  marker hk hu f hf i

lemma absent (hf : ∑ i, f i < 2^w) (j k : ℕ) (hk : k < w)
    (hj : ¬∃ i, u i = j) : (collect (2^w) u f).testBit (k+w*j) = false := by
  have he := unpack (by positivity : 0 < (2:ℕ)^w) j u f hf
  have hz : ∀ i, u i ≠ j := not_exists.mp hj
  simp only [hz,ite_false,sum_const_zero,digit,← pow_mul] at he
  have ht := congrArg (fun z : ℕ => z.testBit k) he
  simpa [Nat.testBit_add,Nat.testBit_mod_two_pow,hk] using ht

lemma all_bits (hw : 0 < w) {a b : ℕ} (h : ∀ j k, k < w →
    a.testBit (k+w*j) = b.testBit (k+w*j)) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simpa only [Nat.mod_add_div] using h (i/w) (i%w) (Nat.mod_lt i hw)

lemma keep (hw : 0 < w) (hu : Function.Injective u) (hf : ∑ i, f i < 2^w)
    (hg : ∑ i, g i < 2^w) : collect (2^w) u f &&& collect (2^w) u g =
      collect (2^w) u (fun i => f i &&& g i) := by
  have hh : ∑ i, (f i &&& g i) < 2^w :=
    (sum_le_sum (fun _ _ => Nat.and_le_left)).trans_lt hf
  refine all_bits hw fun j k hk => ?_
  rw [Nat.testBit_and]
  by_cases h : ∃ i, u i = j
  · obtain ⟨i,rfl⟩ := h
    rw [collect_bit hu hf _ _ hk,collect_bit hu hg _ _ hk,collect_bit hu hh _ _ hk,Nat.testBit_and]
  rw [absent hf _ _ hk h,absent hh _ _ hk h,Bool.false_and]

lemma slide (hw : 0 < w) (hq : q ≤ w) (hu : Function.Injective u)
    (hf : ∑ i, f i < 2^w) (hm : ∑ _ : I, ((2:ℕ)^(w-q)-1) < 2^w) :
    (collect (2^w) u f >>> q) &&& collect (2^w) u (fun _ => 2^(w-q)-1) =
      collect (2^w) u (fun i => f i / 2^q) := by
  have hh : ∑ i, f i / 2^q < 2^w :=
    (sum_le_sum (fun _ _ => Nat.div_le_self _ _)).trans_lt hf
  refine all_bits hw fun j k hk => ?_
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases h : ∃ i, u i = j
  · obtain ⟨i,rfl⟩ := h
    rw [collect_bit hu hm _ _ hk,collect_bit hu hh _ _ hk,
      Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow,← add_assoc]
    by_cases hqk : k < w-q
    · rw [collect_bit hu hf _ _ (by omega),decide_eq_true hqk,Bool.and_true,add_comm q k]
    have hlt : f i < 2^(k+q) :=
      (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
        (hf.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [decide_eq_false hqk,Bool.and_false,Nat.testBit_lt_two_pow hlt]
  rw [absent hm _ _ hk h,absent hh _ _ hk h,Bool.and_false]

end TspKit.Radix
