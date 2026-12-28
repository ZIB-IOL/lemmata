module

public import Lemmata.DasUnitaryZumkeller.General
public import Mathlib.Tactic

@[expose] public section

/-!
# An obstruction from a coprime factor

In the factorization of the unitary divisors of `a * b`, separate the block
`a * U(b)`. If the other blocks have total weight less than `a`, they cannot
compensate for the odd imbalance left in this block by deleting `a * b`.
-/

namespace Lemmata.DasUnitaryZumkeller

open Finset
open scoped Pointwise

namespace Blocks

private theorem unitary_mul {a b : ℕ} (h : Nat.Coprime a b) :
    unitary (a * b) = unitary a * unitary b := by
  ext d
  rw [mem_unitary, mem_mul]
  constructor
  · rintro ⟨hd, hn, hc⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
    rw [Nat.mul_div_mul_comm hx hy, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hc
    exact ⟨x, mem_unitary.mpr ⟨hx, left_ne_zero_of_mul hn, hc.1.1⟩,
      y, mem_unitary.mpr ⟨hy, right_ne_zero_of_mul hn, hc.2.2⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hxa, ha, hx'⟩ := mem_unitary.mp hx
    obtain ⟨hyb, hb, hy'⟩ := mem_unitary.mp hy
    refine ⟨mul_dvd_mul hxa hyb, mul_ne_zero ha hb, ?_⟩
    rw [Nat.mul_div_mul_comm hxa hyb, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hx', (h.coprime_dvd_left hxa).coprime_dvd_right (Nat.div_dvd_of_dvd hyb)⟩,
      ⟨(h.symm.coprime_dvd_left hyb).coprime_dvd_right (Nat.div_dvd_of_dvd hxa), hy'⟩⟩

private theorem sum_mul_subset {a b : ℕ} (h : Nat.Coprime a b)
    {s : Finset ℕ} (hs : s ⊆ unitary b) :
    (∑ d ∈ unitary a * s, d) = (∑ d ∈ unitary a, d) * ∑ d ∈ s, d := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(unitary a ×ˢ s) := by
    refine h.mul_injOn_divisors.mono ?_
    intro z hz
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp (hs hy)).1⟩
  rw [Finset.mul_def, sum_image hi, sum_product, sum_mul]
  exact sum_congr rfl fun x _ => (mul_sum s (fun y : ℕ => y) x).symm

/-- The unitary divisor sum is multiplicative on coprime inputs. -/
theorem sum_unitary_mul {a b : ℕ} (h : Nat.Coprime a b) :
    (∑ d ∈ unitary (a * b), d) = (∑ d ∈ unitary a, d) * ∑ d ∈ unitary b, d := by
  rw [unitary_mul h]
  exact sum_mul_subset h (Subset.refl _)

/-- Lift a balanced partition to each coprime block. -/
theorem balanced_mul {a b : ℕ} (ha : 0 < a) (h : Nat.Coprime a b)
    (hb : Balanced (unitary b)) : Balanced (unitary (a * b)) := by
  obtain ⟨s, hs, hne, -, he⟩ := hb
  rw [unitary_mul h]
  have sub : unitary a * s ⊆ unitary a * unitary b := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
    exact mem_mul.mpr ⟨x, hx, y, hs hy, rfl⟩
  have hpos := sum_pos (fun x hx => pos_of_mem_unitary (hs hx)) hne
  have ht := sum_sdiff (f := fun x : ℕ => x) hs
  rw [← he] at ht
  have hfull := sum_sdiff (f := fun x : ℕ => x) sub
  rw [sum_mul_subset h hs, sum_mul_subset h (Subset.refl _), ← ht, mul_add] at hfull
  have eq := (Nat.add_right_cancel hfull).symm
  have hne' := self_mem_unitary ha.ne'
  refine ⟨_, sub, ?_, ?_, by rw [sum_mul_subset h hs]; exact eq⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨a * x, mem_mul.mpr ⟨a, hne', x, hx, rfl⟩⟩
  · have hpos' := Nat.mul_pos
      (sum_pos (fun _ hx => pos_of_mem_unitary hx) ⟨a, hne'⟩) hpos
    rw [eq] at hpos'
    apply nonempty_of_ne_empty
    intro he'
    rw [he', sum_empty] at hpos'
    exact (lt_irrefl 0) hpos'

private theorem quotient_sums {a b : ℕ} (ha : 0 < a) (h : Nat.Coprime a b)
    (hgap : (∑ d ∈ (unitary a).erase a, d) * (∑ d ∈ unitary b, d) < a) :
    (∑ d ∈ unitary (a * b), d % a) < a ∧
    (∑ d ∈ unitary (a * b), d / a) = ∑ d ∈ unitary b, d := by
  have hi : (unitary b).image (a * ·) ⊆ unitary (a * b) := by
    rw [unitary_mul h]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_mul.mpr ⟨a, self_mem_unitary ha.ne', y, hy, rfl⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d / a) hi
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (mul_left_injOn ha)] at hle
  simp only [Nat.mul_div_cancel_left _ ha] at hle
  have hs := sum_eq_mod_add_div (unitary (a * b)) a
  rw [sum_unitary_mul h, ← add_sum_erase (unitary a) (fun d => d)
    (self_mem_unitary ha.ne'), add_mul] at hs
  have he : (∑ d ∈ unitary (a * b), d / a) = ∑ d ∈ unitary b, d := by
    by_contra hn
    have hl := Nat.mul_le_mul_left a (Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm hn)))
    rw [Nat.mul_succ] at hl
    omega
  rw [he] at hs
  exact ⟨by omega, he⟩

private theorem no_half {U : Finset ℕ} {m q : ℕ} (hm : Odd m) (hmU : q * m ∈ U)
    (hr : ∑ d ∈ U, d % q < q) (he : Even (∑ d ∈ U, d / q)) :
    ¬ Balanced (U.erase (q * m)) := by
  rintro ⟨s, hs, -, -, hsplit⟩
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hr
  have hlo := add_sum_erase U (fun x => x % q) hmU
  have hhi := add_sum_erase U (fun x => x / q) hmU
  rw [Nat.mul_mod_right, zero_add] at hlo
  rw [Nat.mul_div_cancel_left _ hq] at hhi
  have hsl := sum_sdiff (f := fun x => x % q) hs
  have hsh := sum_sdiff (f := fun x => x / q) hs
  have h1 : ∑ x ∈ s, x % q < q := by omega
  have h2 : ∑ x ∈ U.erase (q * m) \ s, x % q < q := by omega
  have hsame := (mod_div_eq_of_sum_eq h1 h2 hsplit).2
  obtain ⟨v, hv⟩ := he
  obtain ⟨w, hw⟩ := hm
  omega

/-- A prime power has only the trivial unitary divisors. -/
theorem unitary_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    unitary (p ^ k) = {1, p ^ k} := by
  ext d
  rw [mem_insert, mem_singleton]
  have hn := (pow_pos hp.pos k).ne'
  constructor
  · intro hd
    obtain ⟨hdv, -, hc⟩ := mem_unitary.mp hd
    by_cases h : p ∣ d
    · have hpe := (hc.coprime_dvd_left h).pow_left k
      have hdd : p ^ k ∣ d := hpe.dvd_of_dvd_mul_right ⟨1, by rw [Nat.mul_div_cancel' hdv, mul_one]⟩
      exact Or.inr (Nat.dvd_antisymm hdv hdd)
    · exact Or.inl ((hp.coprime_pow_of_not_dvd h).eq_one_of_dvd hdv)
  · rintro (rfl | rfl)
    · exact mem_unitary.mpr ⟨one_dvd _, hn, Nat.coprime_one_left _⟩
    · exact self_mem_unitary hn

theorem sum_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    (∑ d ∈ unitary (p ^ k), d) = 1 + p ^ k := by
  have hn : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
  rw [unitary_prime_pow hp, sum_insert (by simpa using hn.ne), sum_singleton]

end Blocks

open Blocks

-- DOCS_BEGIN_BLOCKS
/-- A coprime even factor whose proper blocks have total weight less than that
factor gives a counterexample for every odd balanced base. -/
theorem counterexample_coprime_factor {a b : ℕ} (ha : Even a) (hb : Odd b)
    (h : Nat.Coprime a b) (hbal : Balanced (unitary b))
    (hgap : (∑ d ∈ (unitary a).erase a, d) * (∑ d ∈ unitary b, d) < a) :
    Even (a * b) ∧ Balanced (unitary (a * b)) ∧
      ¬ Balanced ((unitary (a * b)).erase (a * b)) := by
  have ha' := lt_of_le_of_lt (Nat.zero_le _) hgap
  obtain ⟨hr, hq⟩ := quotient_sums ha' h hgap
  refine ⟨ha.mul_right b, balanced_mul ha' h hbal,
    no_half hb (self_mem_unitary (Nat.mul_pos ha' hb.pos).ne') hr ?_⟩
  obtain ⟨s, hs, -, -, he⟩ := hbal
  rw [hq, ← sum_sdiff (f := fun x : ℕ => x) hs, ← he]
  exact ⟨_, rfl⟩
-- DOCS_END_BLOCKS

/-- An explicit criterion for the factor to be a power of two times an odd prime power. -/
theorem counterexample_two_prime_powers {p k t b : ℕ}
    (hp : p.Prime) (hop : Odd p) (hpb : Nat.Coprime p b)
    (hb : Odd b) (hbal : Balanced (unitary b)) (hk : 0 < k) (ht : 0 < t)
    (hgap : (∑ d ∈ unitary b, d) * (1 + 2 ^ k + p ^ t) < 2 ^ k * p ^ t) :
    let m := p ^ t * b
    let n := 2 ^ k * m
    Odd m ∧ (∑ d ∈ unitary m, d) = (1 + p ^ t) * (∑ d ∈ unitary b, d) ∧
      Even n ∧ Balanced (unitary n) ∧ ¬ Balanced ((unitary n).erase n) := by
  have h2p := (Nat.coprime_two_left.mpr hop).pow_left k |>.pow_right t
  have h2b := (Nat.coprime_two_left.mpr hb).pow_left k
  have hpt := hpb.pow_left t
  have he : Even (2 ^ k * p ^ t) :=
    (Nat.even_pow.mpr ⟨by decide, hk.ne'⟩).mul_right _
  have hn : 2 ^ k * p ^ t ≠ 0 := (Nat.mul_pos (by positivity) (pow_pos hp.pos t)).ne'
  have hu := add_sum_erase _ (fun d : ℕ => d) (self_mem_unitary hn)
  rw [sum_unitary_mul h2p, sum_prime_pow Nat.prime_two hk, sum_prime_pow hp ht,
    show (1 + 2 ^ k) * (1 + p ^ t) = 2 ^ k * p ^ t + (1 + 2 ^ k + p ^ t) by ring] at hu
  have hd := counterexample_coprime_factor he hb (h2b.mul_left hpt) hbal
    (by rw [Nat.add_left_cancel hu, mul_comm]; exact hgap)
  dsimp only
  rw [← mul_assoc, sum_unitary_mul hpt, sum_prime_pow hp ht]
  exact ⟨hop.pow.mul hb, rfl, hd⟩

end Lemmata.DasUnitaryZumkeller
