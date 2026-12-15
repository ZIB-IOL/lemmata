module

public import Lemmata.DasUnitaryZumkeller.General
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.DasUnitaryZumkeller

open Finset
open scoped BigOperators Pointwise

private def outsideA : ℕ := 133157
private def outsideQ : ℕ := 4294967296
private def outsideM : ℕ := 1999352355
private def outsideN : ℕ := 8587152977905582080
private def outsideSmall : Finset ℕ :=
  {1, 3, 5, 7, 11, 13, 15, 21, 33, 35, 39, 55, 65, 77, 91, 105,
    143, 165, 195, 231, 273, 385, 429, 455, 715, 1001, 1155, 1365, 2145,
    3003, 5005, 15015}
private def outsideOdd : Finset ℕ := outsideSmall ∪ outsideSmall.image (outsideA * ·)
private def outsideAll : Finset ℕ := outsideOdd ∪ outsideOdd.image (outsideQ * ·)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem outsideOdd_eq : unitary outsideM = outsideOdd := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  have pa : Nat.Prime outsideA := by norm_num [outsideA]
  have hsmall : Nat.divisors 15015 = outsideSmall := by
    change Nat.divisors (3*(5*(7*(11*13)))) = outsideSmall
    simp only [Nat.divisors_mul, p3.divisors, p5.divisors, p7.divisors, p11.divisors, p13.divisors]
    decide +kernel
  change (Nat.divisors (15015*outsideA)).filter _ = outsideOdd
  rw [Nat.divisors_mul, hsmall, pa.divisors]
  decide +kernel

private theorem outsideAll_eq : unitary outsideN = outsideAll := by
  change unitary (2^32 * outsideM) = outsideAll
  rw [unitary_two_pow_mul_aux (by decide : Odd outsideM) 32, outsideOdd_eq]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem outsideOdd_sum : (∑ x ∈ outsideOdd, x) = 4295144448 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem outsideProper_sum :
    (∑ x ∈ outsideAll.erase outsideN, x) = 9860351962145534976 := by decide +kernel

private theorem no_outside_odd_sum (b : Finset ℕ) (hb : b ⊆ outsideOdd) :
    (∑ x ∈ b, x) ≠ 88576 := by
  intro hsum
  by_cases h : b ⊆ outsideSmall
  · have hh : (∑ x ∈ b, x) ≤ ∑ x ∈ outsideSmall, x :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    have hsmall : (∑ x ∈ outsideSmall, x) = 32256 := by decide +kernel
    omega
  · obtain ⟨x, hxb, hn⟩ := Finset.not_subset.mp h
    have hm : x ∈ outsideOdd := hb hxb
    rw [outsideOdd, Finset.mem_union] at hm
    obtain ho | ho := hm
    · exact hn ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho
    have hy1 : 0 < y := by
      by_contra! h
      have hy0 : y = 0 := by omega
      exact (by decide : 0 ∉ outsideSmall) (hy0 ▸ hy)
    have hx : outsideA ≤ outsideA*y := by
      calc
        outsideA = outsideA * 1 := by rw [mul_one]
        _ ≤ outsideA*y := Nat.mul_le_mul_left _ (by omega)
    have hb' : outsideA*y ≤ ∑ x ∈ b, x :=
      Finset.single_le_sum (fun x _ => Nat.zero_le x) hxb
    have ha : outsideA = 133157 := rfl
    omega

private theorem outside_residue (x : ℕ) (hx : x ∈ outsideAll) :
    x % outsideQ = if x ∈ outsideOdd then x else 0 := by
  by_cases ho : x ∈ outsideOdd
  · rw [if_pos ho]
    apply Nat.mod_eq_of_lt
    rw [← outsideOdd_eq] at ho
    have h := Nat.le_of_dvd (by decide : 0 < outsideM) ((mem_unitary.mp ho).1)
    exact lt_of_le_of_lt h (by decide)
  · rw [if_neg ho]
    rw [outsideAll, mem_union] at hx
    obtain h | h := hx
    · exact (ho h).elim
    obtain ⟨y, _, rfl⟩ := mem_image.mp h
    exact Nat.mul_mod_right _ _

private theorem outside_not_balanced : ¬ Balanced ((unitary outsideN).erase outsideN) := by
  rw [outsideAll_eq]
  rintro ⟨s, hs, _, _, heq⟩
  have ht := Finset.sum_sdiff (f := fun x : ℕ => x) hs
  rw [outsideProper_sum, ← heq] at ht
  have hsum : (∑ x ∈ s, x) = 4930175981072767488 := by omega
  let b := s.filter (· ∈ outsideOdd)
  have hb : b ⊆ outsideOdd := fun _ hx => (Finset.mem_filter.mp hx).2
  have hle : (∑ x ∈ b, x) ≤ 4295144448 := by
    rw [← outsideOdd_sum]
    exact sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => Nat.zero_le _)
  have hr := Finset.sum_nat_mod s outsideQ (fun x : ℕ => x)
  rw [hsum] at hr
  have hreplace : (∑ x ∈ s, x % outsideQ) = ∑ x ∈ b, x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x hx => outside_residue x (Finset.mem_of_mem_erase (hs hx))
  rw [hreplace] at hr
  have hq : outsideQ = 4294967296 := rfl
  rw [hq] at hr
  have hposs : (∑ x ∈ b, x) = 88576 ∨ (∑ x ∈ b, x) = 4295055872 := by omega
  rcases hposs with h | h
  · exact no_outside_odd_sum b hb h
  · apply no_outside_odd_sum (outsideOdd \ b) (Finset.sdiff_subset)
    have hh := Finset.sum_sdiff (f := fun x : ℕ => x) hb
    rw [outsideOdd_sum, h] at hh
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem outside_balanced : Balanced (unitary outsideN) := by
  rw [outsideAll_eq]
  let w : Finset ℕ := {15015,1001,77,35}
  let w₀ := w ∪ w.image (outsideA * ·)
  let w₁ := w₀ ∪ w₀.image (outsideQ * ·)
  exact ⟨w₁, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- DOCS_BEGIN_OUTSIDE
/-- The sufficient odd-divisor-sum bound is not necessary for a Das counterexample. -/
theorem counterexample_outside_sum_bound :
    let m : ℕ := 15015 * 133157
    let n : ℕ := 2^32 * m
    Odd m ∧ 2^32 < ∑ d ∈ unitary m, d ∧
      Balanced (unitary n) ∧ ¬ Balanced ((unitary n).erase n) := by
  change Odd outsideM ∧ outsideQ < (∑ d ∈ unitary outsideM, d) ∧
    Balanced (unitary outsideN) ∧ ¬ Balanced ((unitary outsideN).erase outsideN)
  exact ⟨by decide, by rw [outsideOdd_eq, outsideOdd_sum]; decide, outside_balanced,
    outside_not_balanced⟩

-- DOCS_END_OUTSIDE

end Lemmata.DasUnitaryZumkeller
