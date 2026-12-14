module

public import Mathlib

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Finset

/-- T1. End of Prop. 4.8: with p' = 2p and m* = 3 + 8ℓ/p'. -/
theorem exceptional_scalar {p q ℓ : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) (hq : 3 * p ≤ q) (hℓ : 1 ≤ ℓ) :
    (8 / (2 * p) + 32 / q) * (3 + 8 * ℓ / (2 * p)) ≤ 75 * ℓ / p ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hfirst : 8 / (2 * p) + 32 / q ≤ (44 / 3) / p := by
    calc
      8 / (2 * p) + 32 / q ≤ 8 / (2 * p) + 32 / (3 * p) := by gcongr
      _ = (44 / 3) / p := by ring
  have hthree : 3 ≤ ℓ / p := (le_div_iff₀ hp0).2 (by nlinarith)
  have hsecond : 3 + 8 * ℓ / (2 * p) ≤ 5 * ℓ / p := by
    calc
      3 + 8 * ℓ / (2 * p) = 3 + 4 * (ℓ / p) := by ring
      _ ≤ 5 * ℓ / p := by rw [mul_div_assoc]; linarith
  calc
    (8 / (2 * p) + 32 / q) * (3 + 8 * ℓ / (2 * p))
        ≤ ((44 / 3) / p) * (5 * ℓ / p) :=
      mul_le_mul hfirst hsecond (by positivity) (by positivity)
    _ = (220 / 3) * ℓ / p ^ 2 := by ring
    _ ≤ 75 * ℓ / p ^ 2 := by gcongr; norm_num

/-- T2. Dyadic levels j = 4 .. ⌊log₂ n / 4⌋ :  ∑ 1/p_j² = ∑ 4^j ≤ (4/3) √n. -/
theorem sum_four_pow_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Icc 4 (Nat.log 2 n / 4), (4 : ℝ) ^ j ≤ 4 / 3 * Real.sqrt n := by
  let J := Nat.log 2 n / 4
  have hnat : 2 ^ (4 * J) ≤ n := by
    calc
      2 ^ (4 * J) ≤ 2 ^ Nat.log 2 n := by
        gcongr
        exact Nat.mul_div_le (Nat.log 2 n) 4
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow : (4 : ℝ) ^ J ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    calc
      ((4 : ℝ) ^ J) ^ 2 = (16 : ℝ) ^ J := by
        rw [← pow_mul, Nat.mul_comm J 2, pow_mul]
        norm_num
      _ = (2 : ℝ) ^ (4 * J) := by norm_num [pow_mul]
      _ ≤ n := by exact_mod_cast hnat
  calc
    ∑ j ∈ Icc 4 J, (4 : ℝ) ^ j ≤ ∑ j ∈ range (J + 1), (4 : ℝ) ^ j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
      · intro j _ _
        positivity
    _ = ((4 : ℝ) ^ (J + 1) - 1) / 3 := by
      rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
      norm_num
    _ ≤ 4 / 3 * (4 : ℝ) ^ J := by rw [pow_succ]; linarith
    _ ≤ 4 / 3 * Real.sqrt n := by gcongr

/-- T3. A row respects k disjoint implications with probability (1 - p'(1-p'))^k; large k is negligible. -/
theorem matching_scalar {p' : ℝ} {n k : ℕ} (hp0 : 0 < p') (hp : p' ≤ 1 / 8) (hn : 1 ≤ n)
    (hk : 8 * Real.log n / p' ≤ k) : (1 - p' * (1 - p')) ^ k ≤ 1 / (n : ℝ) ^ 7 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase0 : 0 ≤ 1 - p' * (1 - p') := by nlinarith [sq_nonneg p']
  have hbase : 1 - p' * (1 - p') ≤ Real.exp (-(7 / 8) * p') := by
    calc
      1 - p' * (1 - p') ≤ Real.exp (-p' * (1 - p')) := by
        linarith [Real.add_one_le_exp (-p' * (1 - p'))]
      _ ≤ Real.exp (-(7 / 8) * p') := by
        apply Real.exp_le_exp.mpr
        nlinarith
  calc
    (1 - p' * (1 - p')) ^ k ≤ (Real.exp (-(7 / 8) * p')) ^ k :=
      pow_le_pow_left₀ hbase0 hbase k
    _ = Real.exp (-(7 / 8) * p' * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (-(7 * Real.log n)) := by
      apply Real.exp_le_exp.mpr
      have hk' := (div_le_iff₀ hp0).mp hk
      nlinarith
    _ = 1 / (n : ℝ) ^ 7 := by
      rw [Real.exp_neg, show (7 : ℝ) * Real.log n = (7 : ℕ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hn0, one_div]

/-- T4. z (1-y)^(z-1) ≤ 1/(2y) for 0 < y ≤ 1/4. -/
theorem peak_bound {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 4) (z : ℕ) (hz : 1 ≤ z) :
    (z : ℝ) * (1 - y) ^ (z - 1) ≤ 1 / (2 * y) := by
  have hpow : (1 - y) ^ (z - 1) ≤ Real.exp (-y * ((z : ℝ) - 1)) := by
    calc
      (1 - y) ^ (z - 1) ≤ (Real.exp (-y)) ^ (z - 1) := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.add_one_le_exp (-y)]
      _ = Real.exp (-y * ((z : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul, Nat.cast_sub hz, Nat.cast_one]
        congr 1
        ring
  have hexp : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  have hhalf : y * ((z : ℝ) * (1 - y) ^ (z - 1)) ≤ 1 / 2 := by
    calc
      y * ((z : ℝ) * (1 - y) ^ (z - 1)) = (y * z) * (1 - y) ^ (z - 1) := by ring
      _ ≤ (y * z) * Real.exp (-y * ((z : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ Real.exp (y * z - 1) * Real.exp (-y * ((z : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (y * z - 1)]
      _ = Real.exp (y - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-(3 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp (3 / 4) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hexp
  apply (le_div_iff₀ (by positivity : 0 < 2 * y)).2
  nlinarith

/-- A uniform numerical estimate for the logarithmic contribution in the final sum. -/
private theorem log_sqrt_large {x : ℝ} (hx : 1048576 ≤ x) :
    50 * Real.log x * Real.sqrt x + 51 < x := by
  have hx0 : 0 < x := by linarith
  let s := Real.sqrt x
  have hs : (1024 : ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hx
  have hs0 : 0 < s := by linarith
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog1024 : Real.log (1024 : ℝ) ≤ 7 := by
    calc
      Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
        norm_num
      _ ≤ 7 := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log s ≤ 6 + s / 1024 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 1024 by positivity)
    rw [Real.log_div hs0.ne' (by norm_num)] at h
    linarith
  have hlogx : Real.log x = 2 * Real.log s := by
    have h := Real.log_sqrt hx0.le
    change Real.log s = Real.log x / 2 at h
    linarith
  have hmul : 50 * Real.log x * s ≤ 100 * s * (6 + s / 1024) := by
    calc
      50 * Real.log x * s = 100 * s * Real.log s := by rw [hlogx]; ring
      _ ≤ 100 * s * (6 + s / 1024) := by gcongr
  have hsq : 1024 * s ≤ s ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hs0.le]
  change 50 * Real.log x * s + 51 < x
  nlinarith

/-- T5. Final assembly (§4.5): regular total ≤ 48/((n-1)(n-2)), exceptional mass per level
≤ n^-7 + 75 ln n · 4^j /(n(n-1)(n-2)); then the captured mass is < 25 for n ≥ 2^20. -/
theorem final_cap_lt {n : ℕ} (hn : 2 ^ 20 ≤ n) (reg : ℝ) (exc : ℕ → ℝ)
    (hreg : reg ≤ 48 / (((n : ℝ) - 1) * ((n : ℝ) - 2)))
    (hexc : ∀ j ∈ Icc 4 (Nat.log 2 n / 4),
      exc j ≤ 1 / (n : ℝ) ^ 7 + 75 * Real.log n * 4 ^ j / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) :
    (n.choose 2 : ℝ) * (reg + ∑ j ∈ Icc 4 (Nat.log 2 n / 4), exc j) < 25 := by
  let x : ℝ := n
  let S := Icc 4 (Nat.log 2 n / 4)
  have hn1 : 1 ≤ n := by omega
  have hx : (1048576 : ℝ) ≤ x := by
    have h : 1048576 ≤ n := by norm_num at hn; exact hn
    change (1048576 : ℝ) ≤ (n : ℝ)
    exact_mod_cast h
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx2 : 0 < x - 2 := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hcard_nat : S.card ≤ n := by
    dsimp [S]
    rw [Nat.card_Icc]
    have := Nat.log_le_self 2 n
    omega
  have hcard : (S.card : ℝ) ≤ x := by
    change (S.card : ℝ) ≤ (n : ℝ)
    exact_mod_cast hcard_nat
  have hsumpow : ∑ j ∈ S, (4 : ℝ) ^ j ≤ 4 / 3 * Real.sqrt x :=
    sum_four_pow_le_sqrt hn1
  have hsum : ∑ j ∈ S, exc j ≤ (S.card : ℝ) / x ^ 7 +
      100 * Real.log x * Real.sqrt x / (x * (x - 1) * (x - 2)) := by
    calc
      ∑ j ∈ S, exc j ≤ ∑ j ∈ S,
          (1 / x ^ 7 + 75 * Real.log x * 4 ^ j / (x * (x - 1) * (x - 2))) := by
        apply sum_le_sum
        intro j hj
        exact hexc j hj
      _ = (S.card : ℝ) / x ^ 7 +
          (75 * Real.log x / (x * (x - 1) * (x - 2))) * ∑ j ∈ S, (4 : ℝ) ^ j := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div, mul_sum]
        congr 1
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ (S.card : ℝ) / x ^ 7 +
          (75 * Real.log x / (x * (x - 1) * (x - 2))) * (4 / 3 * Real.sqrt x) := by
        gcongr
      _ = (S.card : ℝ) / x ^ 7 +
          100 * Real.log x * Real.sqrt x / (x * (x - 1) * (x - 2)) := by ring
  have htail : (x * (x - 1) / 2) * ((S.card : ℝ) / x ^ 7) ≤ 1 / (x - 2) := by
    have hnum : (S.card : ℝ) * (x - 1) * (x - 2) ≤ 2 * x ^ 6 := by
      calc
        (S.card : ℝ) * (x - 1) * (x - 2) ≤ x * x * x := by gcongr <;> linarith
        _ = x ^ 3 := by ring
        _ ≤ x ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ 2 * x ^ 6 := by nlinarith [pow_nonneg hx0.le 6]
    apply (le_div_iff₀ hx2).2
    calc
      (x * (x - 1) / 2) * ((S.card : ℝ) / x ^ 7) * (x - 2) =
          ((S.card : ℝ) * (x - 1) * (x - 2)) / (2 * x ^ 6) := by
        field_simp [hx0.ne']
      _ ≤ 1 := (div_le_one (by positivity)).2 hnum
  rw [Nat.cast_choose_two ℝ]
  change (x * (x - 1) / 2) * (reg + ∑ j ∈ S, exc j) < 25
  calc
    (x * (x - 1) / 2) * (reg + ∑ j ∈ S, exc j) ≤
        (x * (x - 1) / 2) * (48 / ((x - 1) * (x - 2)) +
          ((S.card : ℝ) / x ^ 7 +
            100 * Real.log x * Real.sqrt x / (x * (x - 1) * (x - 2)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hreg hsum) (by positivity)
    _ = (24 * x + 50 * Real.log x * Real.sqrt x) / (x - 2) +
        (x * (x - 1) / 2) * ((S.card : ℝ) / x ^ 7) := by
      field_simp [hx0.ne', hx1.ne', hx2.ne']
      ring
    _ ≤ (24 * x + 50 * Real.log x * Real.sqrt x) / (x - 2) + 1 / (x - 2) :=
      add_le_add le_rfl htail
    _ = (24 * x + 50 * Real.log x * Real.sqrt x + 1) / (x - 2) := by ring
    _ < 25 := by
      apply (div_lt_iff₀ hx2).2
      have := log_sqrt_large hx
      linarith

/-- T6. Bookkeeping for the rank bound: ⌊mass/25⌋ · 25 ≤ mass, with natural-number division/subtraction. -/
theorem mass_floor_le (n : ℕ) :
    ((n.choose 2 * (Nat.log 2 n / 4 - 3) / 25 : ℕ) : ℝ) * 25
      ≤ (n.choose 2 : ℝ) * ((Nat.log 2 n / 4 - 3 : ℕ) : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self (n.choose 2 * (Nat.log 2 n / 4 - 3)) 25

/-- T7. Number of levels: #(Icc 4 j₁) = j₁ - 3 (natural subtraction), for the total mass. -/
theorem card_levels (n : ℕ) : #(Icc 4 (Nat.log 2 n / 4)) = Nat.log 2 n / 4 - 3 := by
  rw [Nat.card_Icc]
  omega

end Lemmata.SpanningTreeXcLowerBound.Cap

#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.exceptional_scalar
#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.sum_four_pow_le_sqrt
#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.matching_scalar
#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.peak_bound
#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.final_cap_lt
#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.mass_floor_le
#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.card_levels
