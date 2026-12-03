module

public import Lemmata.DasUnitaryZumkeller.Statement
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.DasUnitaryZumkeller

open Finset
open scoped BigOperators Pointwise

private def n : ℕ := 492011520
private def q : ℕ := 32768
private def small : Finset ℕ := {1, 3, 5, 7, 11, 13, 15, 21, 33, 35, 39, 55, 65, 77, 91, 105, 143, 165, 195, 231, 273, 385, 429, 455, 715, 1001, 1155, 1365, 2145, 3003, 5005, 15015}
private def allU : Finset ℕ := small ∪ small.image (q * ·)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem small_divisors : Nat.divisors 15015 = small := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  change Nat.divisors (3*(5*(7*(11*13)))) = small
  simp only [Nat.divisors_mul, p3.divisors, p5.divisors, p7.divisors, p11.divisors, p13.divisors]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem unitary_n : unitary n = allU := by
  change ((Nat.divisors (2^15*15015)).filter (fun d => Nat.Coprime d (n/d))) = allU
  rw [Nat.divisors_mul, Nat.divisors_prime_pow (by decide : Nat.Prime 2), small_divisors]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem before_erase : Balanced (unitary n) := by
  rw [unitary_n]
  refine ⟨{15015,1001,77,35,492011520,32800768,2523136,1146880},
    ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem after_erase : ¬ Balanced ((unitary n).erase n) := by
  rw [unitary_n]
  rintro ⟨s,hs,_,_,heq⟩
  have sumProper : (∑ x ∈ allU.erase n, x) = 564985344 := by decide +kernel
  have sumResidues : (∑ x ∈ allU, x % q) = 32256 := by decide +kernel
  have hs' : s ⊆ allU := hs.trans (Finset.erase_subset _ _)
  have he := Finset.sum_sdiff (f := fun x : ℕ => x) hs
  rw [sumProper, ← heq] at he
  have hsum : (∑ x ∈ s, x) = 282492672 := by omega
  have hle : (∑ x ∈ s, x % q) ≤ (∑ x ∈ allU, x % q) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => Nat.zero_le _)
  rw [sumResidues] at hle
  have hlt : (∑ x ∈ s, x % q) < q := lt_of_le_of_lt hle (by decide)
  have hr := Finset.sum_nat_mod s q (fun x : ℕ => x)
  rw [hsum, Nat.mod_eq_of_lt hlt] at hr
  have hval : 282492672 % q = 32512 := by decide
  rw [hval] at hr
  omega

-- DOCS_BEGIN_MAIN
/-- The concrete even counterexample to Das's conjecture. -/
theorem counterexampleValue : CounterexampleValue := by
  exact ⟨⟨246005760, by decide⟩, before_erase, after_erase⟩

/-- Bhabesh Das's Conjecture 3.1 is false. -/
theorem counterexample : ¬ DasConjecture := by
  intro h
  exact after_erase (h n (by decide) ⟨246005760, by decide⟩ before_erase)
-- DOCS_END_MAIN

end Lemmata.DasUnitaryZumkeller
