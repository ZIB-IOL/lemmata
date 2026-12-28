module

public import Lemmata.DoubleZumkellerFamilies.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Divisor partitions of multiples of 6, 70 and 12

Two orientations of an equal-sum partition on an even number of coprime
copies give equal sizes as well. Conversely, tight bounds on the sum
chosen in one copy can force its value and the parity of its size.
-/

namespace Lemmata.DoubleZumkellerFamilies

open Finset
open Lemmata.DasUnitaryZumkeller (unitary)
open scoped Pointwise

-- DOCS_BEGIN_MAIN
private theorem double_of_twice {D A : Finset ℕ} (h : A ⊆ D)
    (hcard : 2 * A.card = D.card) (hsum : 2 * (∑ x ∈ A, x) = ∑ x ∈ D, x) :
    DoubleBalanced D := by
  have hc := card_sdiff_add_card_eq_card h
  have hs := sum_sdiff (f := fun x : ℕ => x) h
  exact ⟨A, h, by omega, by omega⟩

private theorem both {n : ℕ} (hu : A380289 n) (hd : DoubleBalanced n.divisors) :
    A376862 n := by
  obtain ⟨hn, A, ha, hc, he⟩ := hu
  have h1 : 1 ∈ unitary n := by simp [DasUnitaryZumkeller.unitary, hn.ne']
  have hpos := card_pos.mpr (show (unitary n).Nonempty from ⟨1, h1⟩)
  have h := card_sdiff_add_card_eq_card ha
  exact ⟨⟨hn, hd⟩, A, ha, card_pos.mp (by omega), card_pos.mp (by omega), he⟩

private theorem unitary_mul {m n : ℕ} (h : m.Coprime n) :
    unitary (m * n) = unitary m * unitary n := by
  have hpair (x y : ℕ) (hx : x ∈ m.divisors) (hy : y ∈ n.divisors) :
      Nat.Coprime (x * y) (m * n / (x * y)) ↔ x.Coprime (m / x) ∧ y.Coprime (n / y) := by
    have hxm := Nat.dvd_of_mem_divisors hx
    have hyn := Nat.dvd_of_mem_divisors hy
    have hx' := Nat.Coprime.of_dvd hxm (Nat.div_dvd_of_dvd hyn) h
    have hy' := Nat.Coprime.of_dvd hyn (Nat.div_dvd_of_dvd hxm) h.symm
    rw [Nat.mul_div_mul_comm hxm hyn, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨fun H => ⟨H.1.1, H.2.2⟩, fun H => ⟨⟨H.1, hx'⟩, ⟨hy', H.2⟩⟩⟩
  ext d
  simp only [DasUnitaryZumkeller.unitary, mem_filter, Nat.divisors_mul, mem_mul]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hc⟩
    obtain ⟨hu, hv⟩ := (hpair x y hx hy).mp hc
    exact ⟨x, ⟨hx, hu⟩, y, ⟨hy, hv⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hu⟩, y, ⟨hy, hv⟩, rfl⟩
    exact ⟨⟨x, hx, y, hy, rfl⟩, (hpair x y hx hy).mpr ⟨hu, hv⟩⟩

private theorem block_stats {m n : ℕ} (h : m.Coprime n) {A B : Finset ℕ}
    (ha : A ⊆ m.divisors) (hb : B ⊆ n.divisors) :
    (A * B).card = A.card * B.card ∧
      (∑ x ∈ A * B, x) = (∑ x ∈ A, x) * (∑ x ∈ B, x) := by
  have hinj := h.mul_injOn_divisors.mono (show (↑(A ×ˢ B) : Set (ℕ × ℕ)) ⊆
    ↑(m.divisors ×ˢ n.divisors) from product_subset_product ha hb)
  rw [Finset.mul_def, card_image_of_injOn hinj, card_product, sum_image hinj,
    sum_product, sum_mul_sum]
  exact ⟨rfl, rfl⟩

/-- Give the two orientations of a balanced split to equally many blocks.
The multiplier sums need not agree. -/
private theorem crossed {m n : ℕ} (h : m.Coprime n) {U V A : Finset ℕ}
    (hu : U ⊆ m.divisors) (hv : V ⊆ n.divisors) (ha : A ⊆ U)
    (hs : (∑ x ∈ A, x) = ∑ x ∈ U \ A, x) (hev : Even V.card) :
    DoubleBalanced (U * V) := by
  obtain ⟨r, hr⟩ := hev
  obtain ⟨B, hb, hbc⟩ := exists_subset_card_eq (show r ≤ V.card by omega)
  have hdc : (V \ B).card = B.card := by
    have := card_sdiff_add_card_eq_card hb
    omega
  have hd : Disjoint (A * B) ((U \ A) * (V \ B)) := by
    rw [disjoint_left]
    intro x h₁ h₂
    obtain ⟨a, ha', b, hb', rfl⟩ := mem_mul.mp h₁
    obtain ⟨c, hc', d, hd', he⟩ := mem_mul.mp h₂
    obtain ⟨hc, hca⟩ := mem_sdiff.mp hc'
    have hd := (mem_sdiff.mp hd').1
    have hp : (c, d) = (a, b) := h.mul_injOn_divisors
      (mem_product.mpr ⟨hu hc, hv hd⟩) (mem_product.mpr ⟨hu (ha ha'), hv (hb hb')⟩) he
    have hca' : c = a := congrArg Prod.fst hp
    exact hca (hca'.symm ▸ ha')
  have hsub : A * B ∪ (U \ A) * (V \ B) ⊆ U * V :=
    union_subset (mul_subset_mul ha hb) (mul_subset_mul sdiff_subset sdiff_subset)
  have h₁ := block_stats h (ha.trans hu) (hb.trans hv)
  have h₂ := block_stats h ((sdiff_subset : U \ A ⊆ U).trans hu)
    ((sdiff_subset : V \ B ⊆ V).trans hv)
  have h₃ := block_stats h hu hv
  apply double_of_twice hsub
  · rw [card_union_of_disjoint hd, h₁.1, h₂.1, h₃.1, hdc, ← add_mul, add_comm A.card,
      card_sdiff_add_card_eq_card ha, hbc, hr]
    ring
  · rw [sum_union hd, h₁.2, h₂.2, h₃.2, ← hs, ← mul_add, add_comm (∑ x ∈ B, x),
      sum_sdiff hb, ← sum_sdiff (f := fun x : ℕ => x) ha, ← hs]
    ring

private theorem even_by_pairing (D : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ D, f x ∈ D ∧ f (f x) = x ∧ f x ≠ x) : Even D.card := by
  let L := D.filter (fun x => x < f x)
  have hleft : L ⊆ D := filter_subset _ _
  have hright : D \ L = L.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxD, hxL⟩ := mem_sdiff.mp hx
      obtain ⟨hf, hi, hne⟩ := h x hxD
      have hnx : ¬ x < f x := fun hlt => hxL (mem_filter.mpr ⟨hxD, hlt⟩)
      exact mem_image.mpr ⟨f x, mem_filter.mpr ⟨hf, by omega⟩, hi⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyD, hyf⟩ := mem_filter.mp hy
      obtain ⟨hf, hi, -⟩ := h y hyD
      exact mem_sdiff.mpr ⟨hf, fun hfy => by
        have := (mem_filter.mp hfy).2
        omega⟩
  have hfi : Set.InjOn f (L : Set ℕ) := by
    intro x hx y hy he
    exact (h x (hleft hx)).2.1.symm.trans ((congrArg f he).trans (h y (hleft hy)).2.1)
  have hc := card_sdiff_add_card_eq_card hleft
  rw [hright, card_image_of_injOn hfi] at hc
  exact ⟨L.card, hc.symm⟩

private theorem even_unitary {n : ℕ} (hn : 1 < n) : Even (unitary n).card := by
  apply even_by_pairing _ (n / ·)
  intro d hd
  obtain ⟨hd', hc⟩ := mem_filter.mp hd
  obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.mp hd'
  have hi := Nat.div_div_self hdn hn0
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdn, hn0⟩, ?_⟩, hi, ?_⟩
  · rw [hi]
    exact hc.symm
  · intro he
    have hmul := Nat.mul_div_cancel' hdn
    rw [he] at hc hmul
    rw [(Nat.coprime_self _).mp hc] at hmul
    omega

private theorem even_divisors_mod_three {n : ℕ} (hn : n % 3 = 2) : Even n.divisors.card := by
  apply even_by_pairing _ (n / ·)
  intro d hd
  obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.mp hd
  refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdn, hn0⟩, Nat.div_div_self hdn hn0, ?_⟩
  intro he
  have hmul := Nat.mul_div_cancel' hdn
  rw [he] at hmul
  rw [← hmul, Nat.mul_mod] at hn
  have : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] at hn <;> contradiction

private theorem six_unitary {m : ℕ} (hm : 1 < m) (hc : Nat.Coprime 6 m) : A380289 (6 * m) := by
  refine ⟨by omega, ?_⟩
  rw [unitary_mul hc]
  exact crossed hc (filter_subset _ _) (filter_subset _ _) (A := {6}) (by decide)
    (by decide) (even_unitary hm)

/-- The progression proposed in A376862 is contained in the sequence. -/
theorem progression (k : ℕ) : A376862 (30 + 36 * k) := by
  rw [show 30 + 36 * k = 6 * (5 + 6 * k) by ring]
  have hc : Nat.Coprime 6 (5 + 6 * k) := (Nat.coprime_add_mul_left_right _ _ _).mpr (by decide)
  refine both (six_unitary (by omega) hc) ?_
  rw [Nat.divisors_mul]
  exact crossed hc (Subset.refl _) (Subset.refl _) (A := {6}) (by decide)
    (by decide) (even_divisors_mod_three (by omega))

/-- The progression proposed in A380289 also has equal-size unitary partitions. -/
theorem unitary_progression (k : ℕ) (hk : 0 < k) (h : k % 3 = 0 ∨ k % 3 = 2) :
    A380289 (12 * k + 6) := by
  rw [show 12 * k + 6 = 6 * (2 * k + 1) by ring]
  apply six_unitary (by omega)
  change Nat.gcd 6 (2 * k + 1) = 1
  rw [Nat.gcd_rec]
  rcases h with h | h
  · rw [show (2 * k + 1) % 6 = 1 by omega]
    decide
  · rw [show (2 * k + 1) % 6 = 5 by omega]
    decide

/-! ### A threshold for unitary pseudoperfectness -/

private theorem split_digits {q : ℕ} (hq : 0 < q) {D U V : Finset ℕ}
    (hd : D ⊆ U ∪ V.image (q * ·)) :
    ∃ X ⊆ U, ∃ Y ⊆ V, D.card = X.card + Y.card ∧
      (∑ d ∈ D, d) = (∑ d ∈ X, d) + q * (∑ d ∈ Y, d) := by
  let X := D ∩ U
  let Y := V.filter (fun y => q * y ∈ D \ U)
  have him : D \ X = Y.image (q * ·) := by
    rw [show D \ X = D \ U from sdiff_inter_self_left _ _]
    ext z
    constructor
    · intro hz
      obtain ⟨hzD, hzU⟩ := mem_sdiff.mp hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ((mem_union.mp (hd hzD)).resolve_left hzU)
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hz⟩, rfl⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
  have hi : Set.InjOn (q * ·) (Y : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have hcx := card_sdiff_add_card_eq_card (show X ⊆ D from inter_subset_left)
  have hsx := sum_sdiff (f := fun x : ℕ => x) (show X ⊆ D from inter_subset_left)
  rw [him, card_image_of_injOn hi] at hcx
  rw [him, sum_image hi, ← mul_sum] at hsx
  exact ⟨X, inter_subset_right, Y, filter_subset _ _, by omega, by omega⟩

private theorem unitary_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    unitary (p ^ e) = {1, p ^ e} := by
  have hpos := pow_pos hp.pos e
  ext d
  simp only [DasUnitaryZumkeller.unitary, mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hd, -⟩, hc⟩
    by_cases hpd : p ∣ d
    · right
      have hco := Nat.Coprime.coprime_dvd_left hpd hc
      have hone := (hco.symm.pow_right e).eq_one_of_dvd (Nat.div_dvd_of_dvd hd)
      simpa only [hone, mul_one] using Nat.mul_div_cancel' hd
    · exact Or.inl (hp.coprime_pow_of_not_dvd hpd |>.eq_one_of_dvd hd)
  · rintro (rfl | rfl) <;> simp [hp.ne_zero, Nat.div_self hpos]

private theorem coprime_seventy {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    Nat.Coprime 70 p := by
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  change ¬p ∣ 2 * 5 * 7
  rw [hp.dvd_mul, hp.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩, Nat.not_dvd_of_pos_of_lt (by decide) hp7⟩

private theorem unitary_seventy_mul {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (e : ℕ) :
    unitary (70 * p ^ e) = unitary 70 ∪ (unitary 70).image (p ^ e * ·) := by
  rw [unitary_mul ((coprime_seventy hp hp7).pow_right e), unitary_prime_power hp]
  ext x
  simp only [mem_mul, mem_insert, mem_singleton, mem_union, mem_image]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rcases hv with rfl | rfl
    · exact .inl (by simpa using hu)
    · exact .inr ⟨u, hu, mul_comm _ _⟩
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact ⟨x, h, 1, .inl rfl, mul_one _⟩
    · exact ⟨u, hu, p ^ e, .inr rfl, mul_comm _ _⟩

/-- A representation of 70 times a prime power must use a nonempty
unscaled part whose sum is a multiple of that prime power. -/
private theorem unscaled_multiple {p e : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    {D : Finset ℕ} (hd : D ⊆ (unitary (70 * p ^ e)).erase (70 * p ^ e))
    (he : (∑ d ∈ D, d) = 70 * p ^ e) :
    ∃ X ⊆ unitary 70, X ⊆ D ∧ 0 < (∑ x ∈ X, x) ∧ p ^ e ∣ (∑ x ∈ X, x) := by
  have hsub : D ⊆ (unitary 70 ∩ D) ∪ ((unitary 70).erase 70).image (p ^ e * ·) := by
    intro x hx
    obtain ⟨hne, hu⟩ := mem_erase.mp (hd hx)
    rw [unitary_seventy_mul hp hp7, mem_union] at hu
    rcases hu with hu | hu
    · exact mem_union_left _ (mem_inter.mpr ⟨hu, hx⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      have hy70 : y ≠ 70 := by rintro rfl; exact hne (mul_comm _ _)
      exact mem_union_right _ (mem_image.mpr ⟨y, mem_erase.mpr ⟨hy70, hy⟩, rfl⟩)
  obtain ⟨X, hx, Y, hy, -, hsum⟩ := split_digits (pow_pos hp.pos e) hsub
  rw [he, mul_comm 70] at hsum
  refine ⟨X, hx.trans inter_subset_left, hx.trans inter_subset_right, ?_, ?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_add] at hsum
    have hy70 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hsum
    have h70 : ∀ A ∈ ((unitary 70).erase 70).powerset, (∑ x ∈ A, x) ≠ 70 := by
      decide +kernel
    exact h70 Y (mem_powerset.mpr hy) hy70.symm
  · apply Nat.dvd_of_mod_eq_zero
    have hmod := congrArg (· % p ^ e) hsum
    rw [Nat.mul_mod_right, Nat.add_mul_mod_self_left] at hmod
    exact hmod.symm

private theorem no_pseudo_large {p e : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (ha : 144 < p ^ e) : ¬ A293188 (70 * p ^ e) := by
  rintro ⟨-, D, hd, he⟩
  obtain ⟨X, hx, -, hpos, hdvd⟩ := unscaled_multiple hp hp7 hd he
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hx
    (fun _ _ _ => Nat.zero_le _)
  rw [show (∑ x ∈ unitary 70, x) = 144 by decide +kernel] at h
  exact ha.not_ge ((Nat.le_of_dvd hpos hdvd).trans h)

/-- Combine the two chosen blocks. The only possible occurrence of 1 is in X. -/
private theorem combine_seventy {p e : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (he : 0 < e) {X Y : Finset ℕ} (hx : X ⊆ unitary 70) (hy : Y ⊆ (unitary 70).erase 70)
    (hs : (∑ x ∈ X, x) + p ^ e * (∑ y ∈ Y, y) = 70 * p ^ e) :
    ∃ D ⊆ (unitary (70 * p ^ e)).erase (70 * p ^ e), (∑ d ∈ D, d) = 70 * p ^ e ∧
      (1 ∉ X → 1 ∉ D) := by
  have ha : 1 < p ^ e := one_lt_pow₀ (by omega) he.ne'
  have hdis : Disjoint X (Y.image (p ^ e * ·)) := by
    rw [disjoint_left]
    intro x hxx hyx
    obtain ⟨y, -, rfl⟩ := mem_image.mp hyx
    have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp (hx hxx)).1
    have hcop := (coprime_seventy hp hp7).symm.pow_left e
    have hone := hcop.eq_one_of_dvd ((dvd_mul_right _ y).trans hdiv)
    omega
  refine ⟨X ∪ Y.image (p ^ e * ·), ?_, ?_, ?_⟩
  · rw [unitary_seventy_mul hp hp7]
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · have hsmall := Nat.le_of_dvd (by decide : 0 < 70)
        (Nat.dvd_of_mem_divisors (mem_filter.mp (hx hz)).1)
      exact mem_erase.mpr ⟨by omega, mem_union_left _ (hx hz)⟩
    · obtain ⟨y, hy', rfl⟩ := mem_image.mp hz
      obtain ⟨hy70, hyu⟩ := mem_erase.mp (hy hy')
      refine mem_erase.mpr ⟨?_, mem_union_right _ (mem_image_of_mem _ hyu)⟩
      intro h
      rw [mul_comm 70] at h
      exact hy70 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h)
  · have hin : Set.InjOn (p ^ e * ·) (Y : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h
    rw [sum_union hdis, sum_image hin, ← mul_sum]
    exact hs
  · intro hn h
    obtain ⟨y, -, heq⟩ := mem_image.mp ((mem_union.mp h).resolve_left hn)
    exact ha.not_ge (Nat.le_of_dvd Nat.one_pos ⟨y, heq.symm⟩)

private theorem odd_subset_sum {a : ℕ} (ha : Odd a) (hle : a ≤ 144) :
    ∃ X ⊆ unitary 70, (∑ x ∈ X, x) = a := by
  have h : ((range 145).filter Odd) ⊆
      (unitary 70).powerset.image (fun X => ∑ x ∈ X, x) := by
    decide +kernel
  obtain ⟨X, hx, e⟩ := mem_image.mp (h (mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩))
  exact ⟨X, mem_powerset.mp hx, e⟩

/-- The boundary at 144 is exact for every positive exponent, even or odd. -/
theorem seventy_pseudoperfect_iff {p e : ℕ} (hp : p.Prime) (hp7 : 7 < p) (he : 0 < e) :
    A293188 (70 * p ^ e) ↔ p ^ e ≤ 144 := by
  refine ⟨fun h => le_of_not_gt (fun h' => no_pseudo_large hp hp7 h' h), ?_⟩
  intro hle
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨X, hx, hsum⟩ := odd_subset_sum ho.pow hle
  let Y := ((unitary 70).erase 70).erase 5
  have hy : (∑ y ∈ Y, y) = 69 := by decide +kernel
  obtain ⟨D, hd, hs, -⟩ := combine_seventy hp hp7 he hx
    (show Y ⊆ (unitary 70).erase 70 from erase_subset _ _) (by rw [hsum, hy]; ring)
  exact ⟨Nat.mul_pos (by decide) (pow_pos hp.pos e), D, hd, hs⟩

private def exceptions : Finset ℕ := {83, 97, 109, 113, 137, 139}

/-- The two relevant targets are q and twice q. The corresponding scaled
blocks have coefficient sums 69 and 68. -/
private theorem without_one_options {q : ℕ} (hc : Nat.Coprime 210 q)
    (hq : 1 < q) (hl : q ≤ 144) (hn : q ∉ exceptions) :
    ∃ X ⊆ (unitary 70).erase 1, (∑ x ∈ X, x) = q ∨ (∑ x ∈ X, x) = 2 * q := by
  let S := ((unitary 70).erase 1).powerset.image (fun X => ∑ x ∈ X, x)
  have h : ∀ a ∈ range 145, Nat.Coprime 210 a → 1 < a → a ∉ exceptions →
      a ∈ S ∨ 2 * a ∈ S := by
    decide +kernel
  rcases h q (mem_range.mpr (by omega)) hc hq hn with h | h
  · obtain ⟨X, hx, hs⟩ := mem_image.mp h
    exact ⟨X, mem_powerset.mp hx, Or.inl hs⟩
  · obtain ⟨X, hx, hs⟩ := mem_image.mp h
    exact ⟨X, mem_powerset.mp hx, Or.inr hs⟩

/-- Forbidding the divisor 1 excludes six additional prime powers. -/
theorem seventy_without_one_iff {p e : ℕ} (hp : p.Prime) (hp7 : 7 < p) (he : 0 < e) :
    A342398 (70 * p ^ e) ↔ p ^ e ≤ 144 ∧ p ^ e ∉ ({83, 97, 109, 113, 137, 139} : Finset ℕ) := by
  constructor
  · rintro ⟨hn, D, hd, hs⟩
    have hd' := hd.trans (erase_subset _ _)
    refine ⟨(seventy_pseudoperfect_iff hp hp7 he).mp ⟨hn, D, hd', hs⟩, ?_⟩
    intro hexc
    obtain ⟨X, hx, hxD, hpos, hdvd⟩ := unscaled_multiple hp hp7 hd' hs
    have hx' : X ⊆ (unitary 70).erase 1 := fun x h =>
      mem_erase.mpr ⟨(mem_erase.mp (hd (hxD h))).1, hx h⟩
    have h : ∀ a ∈ exceptions, ∀ b ∈ ((unitary 70).erase 1).powerset,
        0 < (∑ x ∈ b, x) → ¬ a ∣ (∑ x ∈ b, x) := by
      decide +kernel
    exact h _ hexc X (mem_powerset.mpr hx') hpos hdvd
  · rintro ⟨hl, hn⟩
    have hc : Nat.Coprime 210 p := by
      change Nat.Coprime (70 * 3) p
      refine Nat.Coprime.mul_left (coprime_seventy hp hp7) ?_
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    obtain ⟨X, hx, hs⟩ := without_one_options (hc.pow_right e)
      (one_lt_pow₀ (by omega) he.ne') hl hn
    obtain ⟨Y, hy, heq⟩ : ∃ Y ⊆ (unitary 70).erase 70,
        (∑ x ∈ X, x) + p ^ e * (∑ y ∈ Y, y) = 70 * p ^ e := by
      rcases hs with hs | hs
      · refine ⟨{1, 2, 7, 10, 14, 35}, by decide +kernel, ?_⟩
        rw [hs, show (∑ y ∈ ({1, 2, 7, 10, 14, 35} : Finset ℕ), y) = 69 by decide]
        ring
      · refine ⟨{2, 7, 10, 14, 35}, by decide +kernel, ?_⟩
        rw [hs, show (∑ y ∈ ({2, 7, 10, 14, 35} : Finset ℕ), y) = 68 by decide]
        ring
    obtain ⟨D, hd, hsum, h1⟩ := combine_seventy hp hp7 he (hx.trans (erase_subset _ _)) hy heq
    have h1D := h1 (fun h => notMem_erase _ _ (hx h))
    refine ⟨Nat.mul_pos (by decide) (pow_pos hp.pos e), D, ?_, hsum⟩
    intro d h
    exact mem_erase.mpr ⟨fun h' => h1D (h' ▸ h), hd h⟩

/-- Every odd power of a prime greater than seven gives both kinds of
equal-size partitions after multiplication by 70. -/
theorem seventy_partitions {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (t : ℕ) :
    A376862 (70 * p ^ (2*t+1)) ∧ A380289 (70 * p ^ (2*t+1)) := by
  let e := 2*t+1
  have hc := (coprime_seventy hp hp7).pow_right e
  have hg : 1 < p ^ e := one_lt_pow₀ (by omega) (by dsimp [e]; omega)
  have hu : A380289 (70 * p ^ e) := by
    refine ⟨by omega, ?_⟩
    rw [unitary_mul hc]
    exact crossed hc (filter_subset _ _) (filter_subset _ _) (A := {2, 70})
      (by decide +kernel) (by decide +kernel) (even_unitary hg)
  refine ⟨both hu ?_, hu⟩
  rw [Nat.divisors_mul]
  have he : Even (p ^ e).divisors.card := by
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    exact ⟨t + 1, by dsimp [e]; omega⟩
  exact crossed hc (Subset.refl _) (Subset.refl _) (A := {2, 70})
    (by decide +kernel) (by decide +kernel) he

/-- A family refuting the proposed inclusions A376862 in A293188 and
A380289 in A342398. -/
theorem seventy_counterexamples {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (t : ℕ)
    (ha : 144 < p ^ (2*t+1)) :
    let n := 70 * p ^ (2*t+1)
    A376862 n ∧ A380289 n ∧ ¬ A293188 n ∧ ¬ A342398 n := by
  obtain ⟨h1, h2⟩ := seventy_partitions hp hp7 t
  have h3 := no_pseudo_large hp hp7 ha
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨hn, A, ha', he⟩
  exact h3 ⟨hn, A, ha'.trans (erase_subset _ _), he⟩

/-! ### The progression in A347063 -/

private def layers (p e : ℕ) := (12 * p ^ e).divisors

private theorem coprime_twelve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 12 p := by
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  change ¬p ∣ 3 * 4
  rw [hp.dvd_mul]
  exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩

private theorem layer_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    layers p (e+1) = Nat.divisors 12 ∪ (layers p e).image (p * ·) := by
  unfold layers
  rw [Nat.divisors_mul, Nat.divisors_mul]
  ext x
  simp only [mem_mul, Nat.mem_divisors_prime_pow hp, mem_union, mem_image]
  constructor
  · rintro ⟨u, hu, v, ⟨i, hi, rfl⟩, rfl⟩
    rcases i with _ | i
    · exact .inl (by simpa using hu)
    · exact .inr ⟨u * p ^ i, ⟨u, hu, p ^ i, ⟨i, by omega, rfl⟩, rfl⟩, by ring⟩
  · rintro (hx | ⟨y, ⟨u, hu, v, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨x, hx, 1, ⟨0, by omega, by simp⟩, mul_one _⟩
    · exact ⟨u, hu, p ^ (i+1), ⟨i+1, by omega, rfl⟩, by ring⟩

private theorem layer_stats {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (e : ℕ) :
    (layers p e).card = 6 * (e+1) ∧
      (∑ d ∈ layers p e, d) = 28 * (∑ x ∈ (p ^ e).divisors, x) := by
  unfold layers
  rw [Nat.divisors_mul]
  have h := block_stats ((coprime_twelve hp hp5).pow_right e) (Subset.refl _) (Subset.refl _)
  rw [h.1, h.2, show (Nat.divisors 12).card = 6 by decide,
    show (∑ d ∈ Nat.divisors 12, d) = 28 by decide, Nat.divisors_prime_pow hp, card_map, card_range]
  exact ⟨rfl, rfl⟩

private theorem add_layer {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {X Y : Finset ℕ} (hx : X ⊆ Nat.divisors 12) :
    (X ∪ Y.image (p * ·)).card = X.card + Y.card ∧
      (∑ d ∈ X ∪ Y.image (p * ·), d) = (∑ x ∈ X, x) + p * (∑ y ∈ Y, y) := by
  have hd : Disjoint X (Y.image (p * ·)) := by
    rw [disjoint_left]
    intro x hxx hyx
    obtain ⟨y, -, rfl⟩ := mem_image.mp hyx
    have hdiv := (dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors (hx hxx))
    exact (hp.coprime_iff_not_dvd.mp (coprime_twelve hp hp5).symm) hdiv
  have hi : Set.InjOn (p * ·) (Y : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [card_union_of_disjoint hd, card_image_of_injOn hi, sum_union hd, sum_image hi, ← mul_sum]
  exact ⟨rfl, rfl⟩

private theorem layer_sum_step {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (e : ℕ) :
    (∑ d ∈ layers p (e+1), d) = 28 + p * (∑ d ∈ layers p e, d) := by
  rw [layer_step hp, (add_layer hp hp5 (Y := layers p e) (Subset.refl _)).2,
    show (∑ d ∈ Nat.divisors 12, d) = 28 by decide]

private theorem twelve_half_even {X : Finset ℕ} (hx : X ⊆ Nat.divisors 12)
    (hs : (∑ x ∈ X, x) = 14) : Even X.card := by
  have h : ∀ Y ∈ (Nat.divisors 12).powerset, (∑ y ∈ Y, y) = 14 → Even Y.card := by
    decide +kernel
  exact h X (mem_powerset.mpr hx) hs

/-- In base `p > 14`, a selected digit in `[0,28]` congruent to 14 is exactly 14. -/
private theorem half_layers_even {p : ℕ} (hp : p.Prime) (hp14 : 14 < p) (e : ℕ)
    {A : Finset ℕ} (ha : A ⊆ layers p e)
    (he : 2 * (∑ x ∈ A, x) = ∑ x ∈ layers p e, x) : Even A.card := by
  have hp5 : 5 ≤ p := by omega
  induction e generalizing A with
  | zero =>
    simp only [layers, pow_zero, mul_one] at ha he
    rw [show (∑ d ∈ Nat.divisors 12, d) = 28 by decide] at he
    exact twelve_half_even ha (by omega)
  | succ e ih =>
    rw [layer_step hp] at ha
    obtain ⟨X, hx, Y, hy, hc, hsum⟩ := split_digits hp.pos ha
    have hxle : (∑ x ∈ X, x) ≤ 28 := by
      have h := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hx
        (fun _ _ _ => Nat.zero_le _)
      rwa [show (∑ x ∈ Nat.divisors 12, x) = 28 by decide] at h
    let T := 14 * (∑ x ∈ (p ^ e).divisors, x)
    have hT : (∑ x ∈ layers p e, x) = 2*T := by
      rw [(layer_stats hp hp5 e).2]
      dsimp [T]
      ring
    rw [hsum, layer_sum_step hp hp5, hT] at he
    have hb : (∑ x ∈ X, x) + p * (∑ y ∈ Y, y) = 14 + p * T := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [he]
      ring
    have hyT : (∑ y ∈ Y, y) = T := by
      rcases lt_trichotomy (∑ y ∈ Y, y) T with h | h | h
      · have hle := Nat.mul_le_mul_left p (show (∑ y ∈ Y, y) + 1 ≤ T from h)
        rw [mul_add, mul_one] at hle
        omega
      · exact h
      · have hle := Nat.mul_le_mul_left p (show T + 1 ≤ (∑ y ∈ Y, y) from h)
        rw [mul_add, mul_one] at hle
        omega
    rw [hyT] at hb
    rw [hc]
    exact (twelve_half_even hx (by omega)).add (ih hy (by rw [hyT, hT]))

private theorem odd_layers {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : Odd e) :
    DoubleBalanced (layers p e) := by
  unfold layers
  rw [Nat.divisors_mul]
  have hcard : Even (p ^ e).divisors.card := by
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    obtain ⟨r, hr⟩ := he
    exact ⟨r+1, by omega⟩
  exact crossed ((coprime_twelve hp hp5).pow_right e) (Subset.refl _) (Subset.refl _)
    (A := {2, 12}) (by decide) (by decide) hcard

/-- Two new blocks can be appended in opposite orientations. -/
private theorem pair_extension {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : DoubleBalanced (layers p e)) : DoubleBalanced (layers p (e+2)) := by
  obtain ⟨A, ha, hc, hs⟩ := h
  have hca := card_sdiff_add_card_eq_card ha
  have hsa := sum_sdiff (f := fun x : ℕ => x) ha
  have hhalf : 2 * (∑ x ∈ A, x) = ∑ x ∈ layers p e, x := by omega
  let X : Finset ℕ := {2, 12}
  let Y : Finset ℕ := {1, 3, 4, 6}
  have hx : X ⊆ Nat.divisors 12 := by decide
  have hy : Y ⊆ Nat.divisors 12 := by decide
  let B := Y ∪ A.image (p * ·)
  have hb : B ⊆ layers p (e+1) := by
    rw [layer_step hp]
    exact union_subset_union hy (image_subset_image ha)
  let C := X ∪ B.image (p * ·)
  have hC : C ⊆ layers p (e+2) := by
    rw [layer_step hp (e+1)]
    exact union_subset_union hx (image_subset_image hb)
  have hB := add_layer hp hp5 (Y := A) hy
  have hC' := add_layer hp hp5 (Y := B) hx
  apply double_of_twice hC
  · have hbcard : B.card = 4 + A.card := hB.1
    have hccard : C.card = 2 + B.card := hC'.1
    have he := (layer_stats hp hp5 e).1
    have he' := (layer_stats hp hp5 (e+2)).1
    omega
  · have hbs : (∑ x ∈ B, x) = 14 + p * (∑ x ∈ A, x) := hB.2
    have hcs : (∑ x ∈ C, x) = 14 + p * (∑ x ∈ B, x) := hC'.2
    rw [hcs, hbs, layer_sum_step hp hp5 (e+1), layer_sum_step hp hp5 e, ← hhalf]
    ring

private theorem three_layer_seeds {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hsmall : p ≤ 13) :
    DoubleBalanced (layers p 2) := by
  have h : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> first | decide | norm_num at hp
  unfold layers
  rw [Nat.divisors_mul, hp.divisors_sq]
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨{4,5,10,15,25,50,75,100,150}, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨{7,14,21,28,42,49,147,196,294}, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨{3,22,33,44,66,121,363,484,726}, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨{1,26,39,52,78,169,507,676,1014}, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-- Exact classification for the entire family `12 * p ^ e`, for primes `p ≥ 5`
and positive exponents. The divisors of 12 itself have no equal-size split. -/
theorem twelve_classification {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) :
    A347063 (12 * p ^ e) ↔ Odd e ∨ p ≤ 13 := by
  constructor
  · rintro ⟨-, A, ha, hc, hs⟩
    by_contra! h
    obtain ⟨hnot, hbig⟩ := h
    have hp14 : 14 < p := by
      have h14 : p ≠ 14 := by rintro rfl; norm_num at hp
      omega
    have hsum := sum_sdiff (f := fun x : ℕ => x) ha
    have hcard := card_sdiff_add_card_eq_card ha
    have h2 : 2 * (∑ d ∈ A, d) = ∑ d ∈ layers p e, d := by
      unfold layers
      omega
    have heven := half_layers_even hp hp14 e ha h2
    have htotal := (layer_stats hp hp5 e).1
    unfold layers at htotal
    obtain ⟨r, hr⟩ := heven
    have hee : Even e := by simpa using hnot
    obtain ⟨s, hs'⟩ := hee
    omega
  · intro h
    refine ⟨Nat.mul_pos (by decide) (pow_pos hp.pos e), ?_⟩
    by_cases hodd : Odd e
    · exact odd_layers hp hp5 hodd
    have hsmall := h.resolve_left hodd
    have hmore (j : ℕ) : DoubleBalanced (layers p (2 + 2*j)) := by
      induction j with
      | zero => exact three_layer_seeds hp hp5 hsmall
      | succ j ih =>
        rw [show 2 + 2*(j+1) = 2 + 2*j + 2 by omega]
        exact pair_extension hp hp5 ih
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd
    rw [show e = 2 + 2*(r-1) by omega]
    exact hmore (r-1)

-- DOCS_END_MAIN

end Lemmata.DoubleZumkellerFamilies
