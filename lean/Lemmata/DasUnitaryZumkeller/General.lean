module

public import Lemmata.DasUnitaryZumkeller.Statement
public import Mathlib.Tactic

@[expose] public section

/-!
# The obstruction in general

For odd `m` the unitary divisors of `2^k · m` are the unitary divisors of `m` and their multiples
by `2^k`. If `2^k` exceeds the sum `S` of the unitary divisors of `m`, a sum of unitary divisors
of `2^k · m` determines its part below `2^k`: two sets of unitary divisors with equal sums have
equal sums of the elements that divide `m` and equal sums of the others. For the proper unitary
divisors this is impossible, since the two kinds of elements sum to `S` and to `2^k (S - m)`, and
`S` and `S - m` cannot both be even.
-/

namespace Lemmata.DasUnitaryZumkeller

open Finset
open scoped BigOperators Pointwise

theorem mem_unitary {n d : ℕ} : d ∈ unitary n ↔ d ∣ n ∧ n ≠ 0 ∧ Nat.Coprime d (n / d) := by
  simp [unitary, Nat.mem_divisors, and_assoc]

theorem pos_of_mem_unitary {n d : ℕ} (h : d ∈ unitary n) : 0 < d :=
  Nat.pos_of_mem_divisors (Finset.mem_filter.mp h).1

theorem self_mem_unitary {n : ℕ} (hn : n ≠ 0) : n ∈ unitary n := by
  rw [mem_unitary, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

/-! ### Sums of a set and of its multiples by `q` -/

section Split

variable {U : Finset ℕ} {q : ℕ}

/-- A sum is the sum of the remainders plus `q` times the sum of the quotients. -/
theorem sum_eq_mod_add_div (t : Finset ℕ) (q : ℕ) :
    ∑ x ∈ t, x = ∑ x ∈ t, x % q + q * ∑ x ∈ t, x / q := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (Nat.mod_add_div x q).symm

/-- Two sets with equal sums, whose remainders modulo `q` sum to less than `q`, have equal sums
of remainders and equal sums of quotients. -/
theorem mod_div_eq_of_sum_eq {s t : Finset ℕ} (hs : ∑ x ∈ s, x % q < q)
    (ht : ∑ x ∈ t, x % q < q) (h : ∑ x ∈ s, x = ∑ x ∈ t, x) :
    ∑ x ∈ s, x % q = ∑ x ∈ t, x % q ∧ ∑ x ∈ s, x / q = ∑ x ∈ t, x / q := by
  rw [sum_eq_mod_add_div s q, sum_eq_mod_add_div t q] at h
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ x ∈ s, x % q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ x ∈ t, x % q := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ x ∈ s, x / q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ x ∈ t, x / q := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hA, ← hB] at h ⊢
  rw [← ha] at hs
  rw [← hb] at ht
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hs
  have hab : a = b := by
    have h1 : (a + q * A) % q = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have h2 : (b + q * B) % q = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)⟩

theorem lt_of_mem_of_sum_lt (hS : ∑ x ∈ U, x < q) {x : ℕ} (hx : x ∈ U) : x < q :=
  lt_of_le_of_lt (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hx) hS

theorem pos_of_sum_lt (hS : ∑ x ∈ U, x < q) : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hS

theorem mul_left_injOn (hq : 0 < q) : Set.InjOn (q * ·) (U : Set ℕ) :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h

variable (hpos : ∀ x ∈ U, 0 < x) (hS : ∑ x ∈ U, x < q)
include hpos hS

/-- The set and its multiples by `q` are disjoint. -/
theorem disjoint_image_mul : Disjoint U (U.image (q * ·)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
  have h1 : q * y < q := lt_of_mem_of_sum_lt hS hx
  have h2 : q * 1 ≤ q * y := Nat.mul_le_mul_left q (hpos y hy)
  omega

/-- The remainders modulo `q` of the set and its multiples sum to the sum of the set. -/
theorem sum_mod_union_image : ∑ x ∈ U ∪ U.image (q * ·), x % q = ∑ x ∈ U, x := by
  have hq := pos_of_sum_lt hS
  rw [Finset.sum_union (disjoint_image_mul hpos hS), Finset.sum_image (mul_left_injOn hq)]
  have h1 : ∑ x ∈ U, x % q = ∑ x ∈ U, x :=
    Finset.sum_congr rfl fun x hx => Nat.mod_eq_of_lt (lt_of_mem_of_sum_lt hS hx)
  have h2 : ∑ x ∈ U, (q * x) % q = 0 :=
    Finset.sum_eq_zero fun x _ => Nat.mul_mod_right q x
  rw [h1, h2, add_zero]

/-- The quotients by `q` of the set and its multiples sum to the sum of the set. -/
theorem sum_div_union_image : ∑ x ∈ U ∪ U.image (q * ·), x / q = ∑ x ∈ U, x := by
  have hq := pos_of_sum_lt hS
  rw [Finset.sum_union (disjoint_image_mul hpos hS), Finset.sum_image (mul_left_injOn hq)]
  have h1 : ∑ x ∈ U, x / q = 0 :=
    Finset.sum_eq_zero fun x hx => Nat.div_eq_of_lt (lt_of_mem_of_sum_lt hS hx)
  have h2 : ∑ x ∈ U, (q * x) / q = ∑ x ∈ U, x :=
    Finset.sum_congr rfl fun x _ => Nat.mul_div_cancel_left x hq
  rw [h1, h2, zero_add]

/-- **The obstruction.** If `m` is an odd element of `U`, the set `U ∪ q U` without `q m` is not
balanced. -/
theorem not_balanced_erase {m : ℕ} (hmU : m ∈ U) (hm : Odd m) :
    ¬ Balanced ((U ∪ U.image (q * ·)).erase (q * m)) := by
  rintro ⟨a, ha, -, -, heq⟩
  have hq := pos_of_sum_lt hS
  obtain ⟨W, hW⟩ : ∃ W, W = U ∪ U.image (q * ·) := ⟨_, rfl⟩
  rw [← hW] at ha heq
  have hnW : q * m ∈ W := by
    rw [hW]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmU)
  -- the sums of the remainders and of the quotients over the set without `q m`
  have hlo : ∑ x ∈ W.erase (q * m), x % q = ∑ x ∈ U, x := by
    have h := Finset.add_sum_erase W (fun x => x % q) hnW
    rw [hW, sum_mod_union_image hpos hS, Nat.mul_mod_right, zero_add, ← hW] at h
    exact h
  have hhi : m + ∑ x ∈ W.erase (q * m), x / q = ∑ x ∈ U, x := by
    have h := Finset.add_sum_erase W (fun x => x / q) hnW
    rw [hW, sum_div_union_image hpos hS, Nat.mul_div_cancel_left m hq, ← hW] at h
    exact h
  -- both parts have small sums of remainders
  have hsplit_lo := Finset.sum_sdiff (f := fun x : ℕ => x % q) ha
  have hsplit_hi := Finset.sum_sdiff (f := fun x : ℕ => x / q) ha
  rw [hlo] at hsplit_lo
  have h1 : ∑ x ∈ a, x % q < q := by omega
  have h2 : ∑ x ∈ W.erase (q * m) \ a, x % q < q := by omega
  obtain ⟨e1, e2⟩ := mod_div_eq_of_sum_eq h1 h2 heq
  obtain ⟨r, hr⟩ := hm
  omega

/-- If `U` is balanced, then so is `U ∪ q U`. -/
theorem balanced_union_image (h : Balanced U) : Balanced (U ∪ U.image (q * ·)) := by
  obtain ⟨a, ha, hane, -, heq⟩ := h
  have hq := pos_of_sum_lt hS
  have hsplit := Finset.sum_sdiff (f := fun x : ℕ => x) ha
  have hapos : 0 < ∑ x ∈ a, x := by
    obtain ⟨x, hx⟩ := hane
    exact lt_of_lt_of_le (hpos x (ha hx))
      (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hx)
  -- the sums of `U ∪ q U` and of `a ∪ q a`
  have hW : ∑ x ∈ U ∪ U.image (q * ·), x = ∑ x ∈ U, x + q * ∑ x ∈ U, x := by
    rw [Finset.sum_union (disjoint_image_mul hpos hS), Finset.sum_image (mul_left_injOn hq),
      ← Finset.mul_sum]
  have hdisj : Disjoint a (a.image (q * ·)) :=
    Finset.disjoint_of_subset_left ha
      (Finset.disjoint_of_subset_right (Finset.image_subset_image ha)
        (disjoint_image_mul hpos hS))
  have hA : ∑ x ∈ a ∪ a.image (q * ·), x = ∑ x ∈ a, x + q * ∑ x ∈ a, x := by
    rw [Finset.sum_union hdisj, Finset.sum_image (mul_left_injOn hq), ← Finset.mul_sum]
  have hsub : a ∪ a.image (q * ·) ⊆ U ∪ U.image (q * ·) :=
    Finset.union_subset_union ha (Finset.image_subset_image ha)
  have hsplit2 := Finset.sum_sdiff (f := fun x : ℕ => x) hsub
  have heq2 : ∑ x ∈ a ∪ a.image (q * ·), x =
      ∑ x ∈ (U ∪ U.image (q * ·)) \ (a ∪ a.image (q * ·)), x := by
    rw [hW, hA] at hsplit2
    rw [hA]
    have h3 : ∑ x ∈ U, x = 2 * ∑ x ∈ a, x := by omega
    rw [h3] at hsplit2
    have h4 : q * (2 * ∑ x ∈ a, x) = 2 * (q * ∑ x ∈ a, x) := by ring
    omega
  refine ⟨a ∪ a.image (q * ·), hsub, hane.mono Finset.subset_union_left, ?_, heq2⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, Finset.sum_empty, hA] at heq2
  omega

/-- If `U ∪ q U` is balanced, then so is `U`. -/
theorem balanced_of_union_image (h : Balanced (U ∪ U.image (q * ·))) : Balanced U := by
  obtain ⟨s, hs, hsne, -, heq⟩ := h
  have hq := pos_of_sum_lt hS
  -- the set `U` has a positive sum, because `U ∪ q U` is not empty
  have hUpos : 0 < ∑ x ∈ U, x := by
    obtain ⟨x, hx⟩ := hsne
    have hle : ∀ y ∈ U, 0 < ∑ x ∈ U, x := fun y hy =>
      lt_of_lt_of_le (hpos y hy)
        (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hy)
    rcases Finset.mem_union.mp (hs hx) with hxU | hxU
    · exact hle x hxU
    · obtain ⟨y, hy, -⟩ := Finset.mem_image.mp hxU
      exact hle y hy
  obtain ⟨W, hW⟩ : ∃ W, W = U ∪ U.image (q * ·) := ⟨_, rfl⟩
  rw [← hW] at hs heq
  have hlo : ∑ x ∈ W, x % q = ∑ x ∈ U, x := by rw [hW]; exact sum_mod_union_image hpos hS
  have hsplit := Finset.sum_sdiff (f := fun x : ℕ => x % q) hs
  rw [hlo] at hsplit
  have h1 : ∑ x ∈ s, x % q < q := by omega
  have h2 : ∑ x ∈ W \ s, x % q < q := by omega
  obtain ⟨e1, -⟩ := mod_div_eq_of_sum_eq h1 h2 heq
  -- the remainders of a subset of `W` sum to the sum of its part in `U`
  have key : ∀ t : Finset ℕ, t ⊆ W → ∑ x ∈ t, x % q = ∑ x ∈ t ∩ U, x := by
    intro t ht
    have hsd := Finset.sum_sdiff (f := fun x : ℕ => x % q) (Finset.inter_subset_left : t ∩ U ⊆ t)
    rw [Finset.sdiff_inter_self_left] at hsd
    rw [← hsd, add_comm]
    have h3 : ∑ x ∈ t ∩ U, x % q = ∑ x ∈ t ∩ U, x :=
      Finset.sum_congr rfl fun x hx =>
        Nat.mod_eq_of_lt (lt_of_mem_of_sum_lt hS (Finset.mem_inter.mp hx).2)
    have h4 : ∑ x ∈ t \ U, x % q = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨hxt, hxU⟩ := Finset.mem_sdiff.mp hx
      have hxW := ht hxt
      rw [hW, Finset.mem_union] at hxW
      rcases hxW with hxW | hxW
      · exact absurd hxW hxU
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hxW
        exact Nat.mul_mod_right q y
    rw [h3, h4, add_zero]
  have hUW : U ⊆ W := by rw [hW]; exact Finset.subset_union_left
  have e2 : (W \ s) ∩ U = U \ (s ∩ U) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨-, hxs⟩, hxU⟩
      exact ⟨hxU, fun h => hxs h.1⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨⟨hUW hxU, fun h => hx ⟨h, hxU⟩⟩, hxU⟩
  rw [key s hs, key (W \ s) Finset.sdiff_subset, e2] at e1
  have hsplitU := Finset.sum_sdiff (f := fun x : ℕ => x) (Finset.inter_subset_right : s ∩ U ⊆ U)
  refine ⟨s ∩ U, Finset.inter_subset_right, ?_, ?_, e1⟩
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, Finset.sdiff_empty] at e1
    omega
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at e1
    rw [hempty, Finset.sum_empty] at hsplitU
    omega

end Split

/-! ### The unitary divisors of `2^k · m` -/

/-- **The unitary divisors of `2^k · m`.** For odd `m` they are the unitary divisors of `m` and
their multiples by `2^k`. -/
theorem unitary_two_pow_mul_aux {m : ℕ} (hm : Odd m) (k : ℕ) :
    unitary (2 ^ k * m) = unitary m ∪ (unitary m).image (2 ^ k * ·) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hq0 : 0 < 2 ^ k := by positivity
  have hn0 : 2 ^ k * m ≠ 0 := by positivity
  ext d
  simp only [Finset.mem_union, Finset.mem_image, mem_unitary]
  constructor
  · rintro ⟨⟨e, he⟩, -, hcop⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at he
      exact hn0 he
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    rw [he, Nat.mul_div_cancel_left e hdpos] at hcop
    by_cases hodd : Odd d
    · left
      have h2 : Nat.Coprime d (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)
      obtain ⟨c, hc⟩ : d ∣ m := h2.dvd_of_dvd_mul_left ⟨e, he⟩
      have hec : e = 2 ^ k * c :=
        Nat.eq_of_mul_eq_mul_left hdpos (by rw [← he, hc]; ring)
      refine ⟨⟨c, hc⟩, hm0, ?_⟩
      rw [hc, Nat.mul_div_cancel_left c hdpos]
      rw [hec] at hcop
      exact hcop.coprime_mul_left_right
    · right
      have hde : Even d := Nat.not_odd_iff_even.mp hodd
      have h2e : Nat.Coprime (2 ^ k) e :=
        Nat.Coprime.pow_left k (Nat.Coprime.coprime_dvd_left hde.two_dvd hcop)
      obtain ⟨d', rfl⟩ : 2 ^ k ∣ d := h2e.dvd_of_dvd_mul_right ⟨m, by rw [← he]⟩
      have hme : m = d' * e := Nat.eq_of_mul_eq_mul_left hq0 (by rw [he]; ring)
      have hd'pos : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd0)
      refine ⟨d', ⟨⟨e, hme⟩, hm0, ?_⟩, rfl⟩
      rw [hme, Nat.mul_div_cancel_left e hd'pos]
      exact hcop.coprime_mul_left
  · rintro (⟨⟨c, rfl⟩, -, hcop⟩ | ⟨d', ⟨⟨c, rfl⟩, -, hcop⟩, rfl⟩)
    · have hdpos : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm0)
      rw [Nat.mul_div_cancel_left c hdpos] at hcop
      refine ⟨Dvd.dvd.mul_left (dvd_mul_right d c) _, hn0, ?_⟩
      rw [show 2 ^ k * (d * c) = d * (2 ^ k * c) by ring, Nat.mul_div_cancel_left _ hdpos]
      exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (Nat.odd_mul.mp hm).1)) hcop
    · have hd'pos : 0 < d' := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm0)
      rw [Nat.mul_div_cancel_left c hd'pos] at hcop
      refine ⟨mul_dvd_mul_left _ (dvd_mul_right d' c), hn0, ?_⟩
      rw [← mul_assoc, Nat.mul_div_cancel_left c (Nat.mul_pos hq0 hd'pos)]
      exact Nat.Coprime.mul_left
        (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (Nat.odd_mul.mp hm).2)) hcop

namespace Proof

/-- For odd `m` and `2^k` larger than the sum of the unitary divisors of `m`, the proper
unitary divisors of `2^k · m` are not balanced. -/
theorem not_half {m k : ℕ} (hm : Odd m) (hS : ∑ d ∈ unitary m, d < 2 ^ k) :
    ¬ Balanced ((unitary (2 ^ k * m)).erase (2 ^ k * m)) := by
  rw [unitary_two_pow_mul_aux hm k]
  exact not_balanced_erase (fun _ hx => pos_of_mem_unitary hx) hS
    (self_mem_unitary hm.pos.ne') hm

/-- For odd `m` and `2^k` larger than the sum of the unitary divisors of `m`, the unitary
divisors of `2^k · m` are balanced exactly if those of `m` are. -/
theorem balanced_iff {m k : ℕ} (hm : Odd m) (hS : ∑ d ∈ unitary m, d < 2 ^ k) :
    Balanced (unitary (2 ^ k * m)) ↔ Balanced (unitary m) := by
  rw [unitary_two_pow_mul_aux hm k]
  exact ⟨balanced_of_union_image (fun _ hx => pos_of_mem_unitary hx) hS,
    balanced_union_image (fun _ hx => pos_of_mem_unitary hx) hS⟩

/-- The power of two is not `1`, so `2^k · m` is even. -/
theorem even_of_sum_lt {m k : ℕ} (hm : Odd m) (hS : ∑ d ∈ unitary m, d < 2 ^ k) :
    Even (2 ^ k * m) := by
  have h1 : 1 ≤ ∑ d ∈ unitary m, d :=
    le_trans (pos_of_mem_unitary (self_mem_unitary hm.pos.ne'))
      (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
        (self_mem_unitary hm.pos.ne'))
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hS
    omega
  exact (Nat.even_pow.mpr ⟨even_two, hk⟩).mul_right m

end Proof

end Lemmata.DasUnitaryZumkeller
