module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.DasUnitaryZumkeller.Density

open Real

/-- A small positive step reaches any longer open interval after an initial translation. -/
private theorem reach {x y u v : ℝ} {i j : ℕ} (hy : 0 < y)
    (hd : 0 < i * x - j * y) (hw : i * x - j * y < v - u) :
    ∃ t k : ℕ, u < t * x - k * y ∧ t * x - k * y < v := by
  obtain ⟨l, hl⟩ := exists_nat_gt (-u / y)
  have hpos : 0 < u + l * y := by linarith [(div_lt_iff₀ hy).mp hl]
  let d := i * x - j * y
  let z := (u + l * y) / d
  have hlo := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one z)
  have hhi := (le_div_iff₀ hd).mp (Nat.floor_le (div_pos hpos hd).le)
  refine ⟨(⌊z⌋₊ + 1) * i, (⌊z⌋₊ + 1) * j + l, ?_⟩
  push_cast
  change (⌊z⌋₊ : ℝ) * d ≤ u + l * y at hhi
  dsimp only [d] at hhi
  constructor
  · linarith only [hlo]
  · linarith only [hhi, hw]

/-- Dirichlet supplies a small step. It cannot vanish because the powers have different parity. -/
private theorem small_step {δ : ℝ} (hδ : 0 < δ) :
    ∃ i j : ℕ, i * log 17 ≠ j * log 2 ∧ |i * log 17 - j * log 2| < δ := by
  have hy : 0 < log 2 := log_pos (by norm_num)
  have hxy : log 2 < log 17 := log_lt_log (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (div_pos hδ hy) zero_lt_one)
  obtain ⟨hδ', h1⟩ := lt_min_iff.mp hn
  have hnpos : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    norm_num at h1
  obtain ⟨j, i, hi, -, he⟩ := exists_int_int_abs_mul_sub_le (log 17 / log 2) hnpos
  have hratio : 1 < log 17 / log 2 := (one_lt_div hy).mpr hxy
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
  have hj : 0 < j := by
    have hge := le_mul_of_one_le_left (div_pos (hy.trans hxy) hy).le hi'
    have hlt := (abs_lt.mp (he.trans_lt h1)).2
    have hj' : (0 : ℝ) < j := by linarith only [hge, hratio, hlt]
    exact_mod_cast hj'
  refine ⟨i.toNat, j.toNat, ?_, ?_⟩
  · intro h
    have heq : (17 : ℝ) ^ i.toNat = 2 ^ j.toNat := by
      apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
      rwa [log_pow, log_pow]
    have hn' : 17 ^ i.toNat = (2 : ℕ) ^ j.toNat := by exact_mod_cast heq
    have hodd : Odd (17 ^ i.toNat : ℕ) := (by decide : Odd (17 : ℕ)).pow
    rw [hn'] at hodd
    exact Nat.not_even_iff_odd.mpr hodd (Nat.even_pow.mpr ⟨by decide, by omega⟩)
  · have hb := (lt_div_iff₀ hy).mp (he.trans_lt hδ')
    rw [← abs_of_pos hy, ← abs_mul, sub_mul, mul_assoc, abs_of_pos hy, div_mul_cancel₀ _ hy.ne'] at hb
    rw [← Int.cast_natCast i.toNat, ← Int.cast_natCast j.toNat,
      Int.toNat_of_nonneg hi.le, Int.toNat_of_nonneg hj.le]
    exact hb

/-- The ratios of the two prime powers meet every positive open interval at unbounded
exponents. We work additively until the last step. -/
private theorem log_interval {u v : ℝ} (huv : u < v) (B : ℕ) :
    ∃ k t : ℕ, B ≤ k ∧ B ≤ t ∧ u < t * log 17 - k * log 2 ∧ t * log 17 - k * log 2 < v := by
  obtain ⟨i, j, hne, hsmall⟩ := small_step (sub_pos.mpr huv)
  let c := ((B : ℝ) + 1) * (log 17 - log 2)
  obtain ⟨s, r, hlo, hhi⟩ :
      ∃ s r : ℕ, u - c < s * log 17 - r * log 2 ∧ s * log 17 - r * log 2 < v - c := by
    rcases lt_or_gt_of_ne hne with hd | hd
    · obtain ⟨r, s, hl, hr⟩ := reach (u := c - v) (v := c - u)
        (log_pos (by norm_num : (1 : ℝ) < 17)) (sub_pos.mpr hd)
        (by linarith only [(abs_lt.mp hsmall).1])
      exact ⟨s, r, by linarith only [hr], by linarith only [hl]⟩
    · exact reach (log_pos (by norm_num)) (sub_pos.mpr hd)
        (by linarith only [(abs_lt.mp hsmall).2])
  refine ⟨B + 1 + r, B + 1 + s, by omega, by omega, ?_⟩
  push_cast
  dsimp only [c] at hlo hhi
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

private theorem dominant_product {q a : ℕ} (hq : 65536 ≤ q) (ha : 65536 ≤ a) :
    32256 * (1 + q + a) < q * a := by
  linarith only [hq, ha, Nat.mul_le_mul_right a hq, Nat.mul_le_mul_right q ha]

/-- The normalized divisor sums meet every positive open interval at unbounded
exponents, even under the dominance condition for the two large prime powers. -/
theorem dense_ratios (u v : ℝ) (hu : 0 < u) (huv : u < v) (B : ℕ) :
    ∃ k t : ℕ, B ≤ k ∧ 0 < k ∧ 0 < t ∧
      32256 * (1 + 2 ^ k + 17 ^ t) < 2 ^ k * 17 ^ t ∧
      u < ((1 + (17 : ℝ) ^ t) * 32256) / 2 ^ k ∧
      ((1 + (17 : ℝ) ^ t) * 32256) / 2 ^ k < v := by
  let δ := (v - u) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (32256 / δ) (by norm_num : (1 : ℝ) < 2)
  have hw : u < u + δ := by linarith
  have hu' := hu.trans hw
  have hlog : log u - log 32256 < log (u + δ) - log 32256 :=
    sub_lt_sub_right (log_lt_log hu hw) _
  obtain ⟨k, t, hk, ht, hlo, hhi⟩ := log_interval hlog (max B (max 16 N))
  obtain ⟨hB, hk'⟩ := max_le_iff.mp hk
  obtain ⟨hk16, hNk⟩ := max_le_iff.mp hk'
  have ht4 : 4 ≤ t := by omega
  have hq : 65536 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (by decide) hk16
  have ha : 65536 ≤ 17 ^ t :=
    le_trans (by decide : 65536 ≤ 17 ^ 4) (Nat.pow_le_pow_right (by decide) ht4)
  refine ⟨k, t, hB, by omega, by omega, dominant_product hq ha, ?_, ?_⟩
  · have hl : u * 2 ^ k < (32256 : ℝ) * 17 ^ t := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul hu.ne' (by positivity), log_mul (by norm_num) (by positivity),
        log_pow, log_pow]
      linarith only [hlo]
    apply (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr
    linarith only [hl]
  · have hh : (32256 : ℝ) * 17 ^ t < (u + δ) * 2 ^ k := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by norm_num) (by positivity), log_mul hu'.ne' (by positivity),
        log_pow, log_pow]
      linarith only [hhi]
    have hsmall := (div_lt_iff₀ hδ).mp
      (hN.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNk))
    apply (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr
    unfold δ at hh hsmall
    linarith only [hh, hsmall]

end Lemmata.DasUnitaryZumkeller.Density
