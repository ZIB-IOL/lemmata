module

public import Lemmata.DasUnitaryZumkeller.Statement
public import Lemmata.DasUnitaryZumkeller.General
public import Lemmata.DasUnitaryZumkeller.Outside
public import Lemmata.DasUnitaryZumkeller.Density
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.DasUnitaryZumkeller

open Finset
open scoped BigOperators Pointwise

private def n : ℕ := 492011520
private def q : ℕ := 32768
private def small : Finset ℕ := {1, 3, 5, 7, 11, 13, 15, 21, 33, 35, 39, 55, 65, 77, 91, 105, 143, 165, 195, 231, 273, 385, 429, 455, 715, 1001, 1155, 1365, 2145, 3003, 5005, 15015}
private def allU : Finset ℕ := small ∪ small.image (q * ·)

private theorem small_divisors : Nat.divisors 15015 = small := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  change Nat.divisors (3*(5*(7*(11*13)))) = small
  simp only [Nat.divisors_mul, p3.divisors, p5.divisors, p7.divisors, p11.divisors, p13.divisors]
  decide +kernel

private theorem unitary_m : unitary 15015 = small := by
  change (Nat.divisors 15015).filter (fun d => Nat.Coprime d (15015 / d)) = small
  rw [small_divisors]
  decide +kernel

private theorem unitary_n : unitary n = allU := by
  change unitary (2^15*15015) = allU
  rw [unitary_two_pow_mul_aux (by decide : Odd 15015) 15, unitary_m]; rfl

private theorem before_erase : Balanced (unitary n) := by
  rw [unitary_n]
  refine ⟨{15015,1001,77,35,492011520,32800768,2523136,1146880},
    ?_, ?_, ?_, ?_⟩ <;> decide +kernel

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

/-! ### The odd part `15015` and the powers of two -/

private theorem balanced_m : Balanced (unitary 15015) := by
  rw [unitary_m]
  exact ⟨{15015, 1001, 77, 35}, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

private theorem sum_m : ∑ d ∈ unitary 15015, d = 32256 := by
  rw [unitary_m]
  decide +kernel

private theorem half_small (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 14) :
    Balanced ((unitary (2 ^ k * 15015)).erase (2 ^ k * 15015)) := by
  rw [unitary_two_pow_mul_aux (by decide : Odd 15015) k, unitary_m]
  interval_cases k
  · exact ⟨{15015, 154, 182, 2002, 6006, 10010},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{3003, 15015, 140, 420, 12012, 20020},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{33, 195, 3640, 17160, 24024, 40040},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{77, 91, 7280, 18480, 48048, 80080},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{105, 231, 3360, 32032, 96096, 160160},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{143, 273, 45760, 64064, 137280, 320320},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{5, 3003, 91520, 384384, 640640},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{7, 231, 273, 385, 42240, 349440, 549120, 1281280},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{17920, 46592, 512512, 591360, 698880, 2562560},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{91, 165, 168960, 394240, 732160, 1025024, 1397760, 5125120},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{33, 77, 273, 385, 337920, 931840, 6150144, 10250240},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{105, 231, 455, 1001, 946176, 1576960, 12300288, 20500480},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{39, 165, 5005, 15015, 860160, 11182080, 17571840, 41000960},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{65, 231, 1001, 3003, 5005, 15015, 1720320, 22364160, 35143680, 82001920},
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- DOCS_BEGIN_MAIN
/-- The concrete even counterexample to Das's conjecture. -/
theorem counterexampleValue : CounterexampleValue := by
  exact ⟨⟨246005760, by decide⟩, before_erase, after_erase⟩

/-- Bhabesh Das's Conjecture 3.1 is false. -/
theorem counterexample : ¬ DasConjecture := by
  intro h
  exact after_erase (h n (by decide) ⟨246005760, by decide⟩ before_erase)

/-- The unitary divisors of `2^k · m` for odd `m`. -/
theorem unitary_two_pow_mul : UnitaryTwoPowMul := fun _ k hm => unitary_two_pow_mul_aux hm k

/-- The obstruction: no balanced split of the proper unitary divisors of `2^k · m` when `2^k`
exceeds the sum of the unitary divisors of the odd number `m`. -/
theorem not_half_zumkeller : NotHalfZumkeller := fun _ _ hm hS => Proof.not_half hm hS

/-- With such a power of two, `2^k · m` is unitary Zumkeller exactly if `m` is. -/
theorem zumkeller_iff : ZumkellerIff := fun _ _ hm hS => Proof.balanced_iff hm hS

/-- Every odd unitary Zumkeller number gives counterexamples. -/
theorem counterexample_family : CounterexampleFamily := fun _ _ hm hb hS =>
  ⟨Proof.even_of_sum_lt hm hS, (Proof.balanced_iff hm hS).mpr hb, Proof.not_half hm hS⟩

/-- The numbers `2^k · 15015`, `k ≥ 15`, are counterexamples. -/
theorem counterexample_powers : CounterexamplePowers := fun k hk =>
  counterexample_family 15015 k (by decide) balanced_m
    (by rw [sum_m]; exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

/-- The numbers `2^k · 15015`, `1 ≤ k ≤ 14`, are not counterexamples. -/
theorem smaller_powers_half : SmallerPowersHalf := half_small
-- DOCS_END_MAIN

-- DOCS_BEGIN_OUTSIDE
/-- The sufficient odd-divisor-sum bound is not necessary for a Das counterexample. -/
theorem counterexample_outside_sum_bound :
    let m : ℕ := 15015 * 133157
    let n : ℕ := 2^32 * m
    Odd m ∧ 2^32 < ∑ d ∈ unitary m, d ∧
      Balanced (unitary n) ∧ ¬ Balanced ((unitary n).erase n) := by
  dsimp only
  rw [show (15015 : ℕ) * 133157 = 133157^1 * 15015 by norm_num]
  obtain ⟨ho, hs, -, hb, hn⟩ := counterexample_two_prime_powers (p := 133157)
    (k := 32) (t := 1) (by norm_num) (by decide) (by decide)
    (by decide) balanced_m (by decide) (by decide) (by rw [sum_m]; decide)
  rw [sum_m] at hs
  exact ⟨ho, by rw [hs]; decide, hb, hn⟩

/-- A whole family with the same power of two and an unbounded odd-part sum. -/
theorem counterexample_fixed_two_power (t : ℕ) (ht : 0 < t) :
    let m := 63521 ^ t * 15015
    let n := 2 ^ 16 * m
    Odd m ∧ (∑ d ∈ unitary m, d) = (1 + 63521 ^ t) * 32256 ∧
      2 ^ 16 < (∑ d ∈ unitary m, d) ∧
      Even n ∧ Balanced (unitary n) ∧ ¬ Balanced ((unitary n).erase n) := by
  have ha := Nat.pow_le_pow_right (by decide : 0 < 63521) ht
  rw [pow_one] at ha
  obtain ⟨ho, hs, he⟩ := counterexample_two_prime_powers (p := 63521) (k := 16)
    (by norm_num) (by decide) (by decide) (by decide) balanced_m (by decide) ht
    (by rw [sum_m]; norm_num; omega)
  rw [sum_m] at hs
  exact ⟨ho, hs, by rw [hs]; norm_num; omega, he⟩
-- DOCS_END_OUTSIDE

-- DOCS_BEGIN_DENSITY
/-- Counterexamples have odd-part divisor sums at every positive relative scale.
The exponent of two can be required to exceed any given bound. -/
theorem counterexample_dense_ratios (u v : ℝ) (hu : 0 < u) (huv : u < v) (B : ℕ) :
    ∃ k t : ℕ, B ≤ k ∧ 0 < k ∧ 0 < t ∧
      let m := 17 ^ t * 15015
      let n := 2 ^ k * m
      let r := ((∑ d ∈ unitary m, d : ℕ) : ℝ) / 2 ^ k
      Odd m ∧ u < r ∧ r < v ∧
        Even n ∧ Balanced (unitary n) ∧ ¬ Balanced ((unitary n).erase n) := by
  obtain ⟨k, t, hB, hk, ht, hg, hlo, hhi⟩ := Density.dense_ratios u v hu huv B
  obtain ⟨ho, hs, he⟩ := counterexample_two_prime_powers (p := 17)
    (by decide) (by decide) (by decide) (by decide) balanced_m hk ht (by rwa [sum_m])
  rw [sum_m] at hs
  refine ⟨k, t, hB, hk, ht, ho, ?_, ?_, he⟩
  · rw [hs]
    push_cast
    exact hlo
  · rw [hs]
    push_cast
    exact hhi
-- DOCS_END_DENSITY

end Lemmata.DasUnitaryZumkeller
