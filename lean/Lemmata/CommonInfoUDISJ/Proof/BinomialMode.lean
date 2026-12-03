module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# A lower bound for binomial coefficients near the middle

For `m ≤ n`, `(n + 1) · C(n, m) ≥ 2^n · exp (-(2m - n)² / n)`. The term of index
`m` is the largest term in the binomial expansion of `(m + (n - m))^n`, so
`n^n ≤ (n + 1) · C(n, m) · m^m · (n - m)^(n - m)`, and `1 + x ≤ exp x` bounds
`m^m (n - m)^(n - m)` by `(n / 2)^n · exp ((2m - n)² / n)`.
-/

namespace Lemmata.CommonInfoUDISJ

open Real

/-- The terms of the binomial expansion of `(m + (n - m))^n` increase up to the index `m`. -/
theorem binomialTerm_le_succ {n m j : ℕ} (hm : m ≤ n) (hj : j + 1 ≤ m) :
    n.choose j * m ^ j * (n - m) ^ (n - j) ≤
      n.choose (j + 1) * m ^ (j + 1) * (n - m) ^ (n - (j + 1)) := by
  have hkey : n.choose j * (n - m) ≤ n.choose (j + 1) * m := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    have h1 := Nat.choose_succ_right_eq n j
    have h2 : (n - m) * (j + 1) ≤ (n - j) * m := by
      zify [hm, (by omega : j ≤ n)]
      nlinarith
    calc n.choose j * (n - m) * (j + 1) = n.choose j * ((n - m) * (j + 1)) := by ring
      _ ≤ n.choose j * ((n - j) * m) := Nat.mul_le_mul_left _ h2
      _ = n.choose (j + 1) * (j + 1) * m := by rw [h1]; ring
      _ = n.choose (j + 1) * m * (j + 1) := by ring
  have e : n - j = n - (j + 1) + 1 := by omega
  calc n.choose j * m ^ j * (n - m) ^ (n - j) =
        n.choose j * (n - m) * (m ^ j * (n - m) ^ (n - (j + 1))) := by
        rw [e, pow_succ]
        ring
    _ ≤ n.choose (j + 1) * m * (m ^ j * (n - m) ^ (n - (j + 1))) :=
        Nat.mul_le_mul_right _ hkey
    _ = n.choose (j + 1) * m ^ (j + 1) * (n - m) ^ (n - (j + 1)) := by
        rw [pow_succ]
        ring

/-- The terms of the binomial expansion of `(m + (n - m))^n` decrease from the index `m`. -/
theorem binomialTerm_succ_le {n m j : ℕ} (hm : m ≤ j) (hj : j + 1 ≤ n) :
    n.choose (j + 1) * m ^ (j + 1) * (n - m) ^ (n - (j + 1)) ≤
      n.choose j * m ^ j * (n - m) ^ (n - j) := by
  have hkey : n.choose (j + 1) * m ≤ n.choose j * (n - m) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    have h1 := Nat.choose_succ_right_eq n j
    have h2 : (n - j) * m ≤ (n - m) * (j + 1) := by
      zify [(by omega : m ≤ n), (by omega : j ≤ n)]
      nlinarith
    calc n.choose (j + 1) * m * (j + 1) = n.choose (j + 1) * (j + 1) * m := by ring
      _ = n.choose j * ((n - j) * m) := by rw [h1]; ring
      _ ≤ n.choose j * ((n - m) * (j + 1)) := Nat.mul_le_mul_left _ h2
      _ = n.choose j * (n - m) * (j + 1) := by ring
  have e : n - j = n - (j + 1) + 1 := by omega
  calc n.choose (j + 1) * m ^ (j + 1) * (n - m) ^ (n - (j + 1)) =
        n.choose (j + 1) * m * (m ^ j * (n - m) ^ (n - (j + 1))) := by
        rw [pow_succ]
        ring
    _ ≤ n.choose j * (n - m) * (m ^ j * (n - m) ^ (n - (j + 1))) :=
        Nat.mul_le_mul_right _ hkey
    _ = n.choose j * m ^ j * (n - m) ^ (n - j) := by
        rw [e, pow_succ]
        ring

/-- **The largest term.** The term of index `m` is the largest term of the binomial expansion
of `(m + (n - m))^n`. -/
theorem binomialTerm_le {n m : ℕ} (hm : m ≤ n) (j : ℕ) (hj : j ≤ n) :
    n.choose j * m ^ j * (n - m) ^ (n - j) ≤ n.choose m * m ^ m * (n - m) ^ (n - m) := by
  rcases le_total j m with hjm | hmj
  · -- below `m`
    have hdown : ∀ d, d ≤ m → n.choose (m - d) * m ^ (m - d) * (n - m) ^ (n - (m - d)) ≤
        n.choose m * m ^ m * (n - m) ^ (n - m) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have h1 := binomialTerm_le_succ (j := m - (d + 1)) hm (by omega)
        have e : m - (d + 1) + 1 = m - d := by omega
        rw [e] at h1
        exact h1.trans (ih (by omega))
    have h := hdown (m - j) (Nat.sub_le m j)
    rwa [Nat.sub_sub_self hjm] at h
  · -- above `m`
    have hup : ∀ d, m + d ≤ n → n.choose (m + d) * m ^ (m + d) * (n - m) ^ (n - (m + d)) ≤
        n.choose m * m ^ m * (n - m) ^ (n - m) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have h1 := binomialTerm_succ_le (n := n) (m := m) (j := m + d) (by omega) (by omega)
        exact h1.trans (ih (by omega))
    have h := hup (j - m) (by omega)
    rwa [Nat.add_sub_cancel' hmj] at h

/-- `n^n ≤ (n + 1) · C(n, m) · m^m · (n - m)^(n - m)`. -/
theorem pow_self_le_succ_mul_binomialTerm {n m : ℕ} (hm : m ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose m * m ^ m * (n - m) ^ (n - m)) := by
  have h1 : n ^ n = ∑ j ∈ Finset.range (n + 1), m ^ j * (n - m) ^ (n - j) * n.choose j := by
    have h := add_pow m (n - m) n
    rw [Nat.add_sub_cancel' hm] at h
    simpa using h
  rw [h1]
  calc ∑ j ∈ Finset.range (n + 1), m ^ j * (n - m) ^ (n - j) * n.choose j ≤
        ∑ _j ∈ Finset.range (n + 1), n.choose m * m ^ m * (n - m) ^ (n - m) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h := binomialTerm_le hm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        calc m ^ j * (n - m) ^ (n - j) * n.choose j =
              n.choose j * m ^ j * (n - m) ^ (n - j) := by ring
          _ ≤ _ := h
    _ = (n + 1) * (n.choose m * m ^ m * (n - m) ^ (n - m)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **A lower bound for binomial coefficients.** For `m ≤ n`,
`2^n · exp (-(2m - n)² / n) ≤ (n + 1) · C(n, m)`. -/
theorem two_pow_mul_exp_le_choose {n m : ℕ} (hm : m ≤ n) :
    (2 : ℝ) ^ n * exp (-((2 * (m : ℝ) - n) ^ 2 / n)) ≤ (n + 1) * (n.choose m : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 * (m : ℝ) - n) / n := ⟨_, rfl⟩
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx1 : 0 ≤ 1 + x := by
    rw [hx, ← sub_nonneg]
    have : 1 + (2 * (m : ℝ) - n) / n - 0 = 2 * m / n := by field_simp; ring
    rw [this]
    positivity
  have hx2 : 0 ≤ 1 - x := by
    rw [hx]
    have : 1 - (2 * (m : ℝ) - n) / n = 2 * (n - m) / n := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) hn0.le
  have em : (m : ℝ) = n / 2 * (1 + x) := by
    rw [hx]
    field_simp
    ring
  have enm : ((n - m : ℕ) : ℝ) = n / 2 * (1 - x) := by
    rw [Nat.cast_sub hm, hx]
    field_simp
    ring
  -- the two powers
  have h1 : (1 + x) ^ m ≤ exp (m * x) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hx1 (by linarith [add_one_le_exp x]) m
  have h2 : (1 - x) ^ (n - m) ≤ exp (((n - m : ℕ) : ℝ) * -x) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hx2 (by linarith [add_one_le_exp (-x)]) (n - m)
  have hexp : exp (m * x) * exp (((n - m : ℕ) : ℝ) * -x) = exp ((2 * (m : ℝ) - n) ^ 2 / n) := by
    rw [← exp_add, Nat.cast_sub hm, hx]
    congr 1
    field_simp
    ring
  have hprod : (1 + x) ^ m * (1 - x) ^ (n - m) ≤ exp ((2 * (m : ℝ) - n) ^ 2 / n) := by
    rw [← hexp]
    exact mul_le_mul h1 h2 (pow_nonneg hx2 _) (exp_pos _).le
  -- the integer inequality
  have hint := pow_self_le_succ_mul_binomialTerm hm
  have hreal : (n : ℝ) ^ n ≤ (n + 1) * ((n.choose m : ℝ) * (m : ℝ) ^ m *
      ((n - m : ℕ) : ℝ) ^ (n - m)) := by exact_mod_cast hint
  have hsplit : (n / 2 : ℝ) ^ m * (n / 2 : ℝ) ^ (n - m) = (n / 2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  have hterm : (m : ℝ) ^ m * ((n - m : ℕ) : ℝ) ^ (n - m) =
      (n / 2 : ℝ) ^ n * ((1 + x) ^ m * (1 - x) ^ (n - m)) := by
    rw [← hsplit]
    conv_lhs => rw [em, enm]
    rw [mul_pow, mul_pow]
    ring
  have hhalf : (0 : ℝ) < (n / 2 : ℝ) ^ n := by positivity
  have hC0 : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
  -- combine
  have h3 : (n : ℝ) ^ n ≤ (n + 1) * (n.choose m : ℝ) * ((n / 2 : ℝ) ^ n *
      exp ((2 * (m : ℝ) - n) ^ 2 / n)) := by
    calc (n : ℝ) ^ n ≤ (n + 1) * ((n.choose m : ℝ) * (m : ℝ) ^ m *
          ((n - m : ℕ) : ℝ) ^ (n - m)) := hreal
      _ = (n + 1) * (n.choose m : ℝ) * ((m : ℝ) ^ m * ((n - m : ℕ) : ℝ) ^ (n - m)) := by ring
      _ = (n + 1) * (n.choose m : ℝ) * ((n / 2 : ℝ) ^ n *
          ((1 + x) ^ m * (1 - x) ^ (n - m))) := by rw [hterm]
      _ ≤ (n + 1) * (n.choose m : ℝ) * ((n / 2 : ℝ) ^ n *
          exp ((2 * (m : ℝ) - n) ^ 2 / n)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hhalf.le) ?_
          positivity
  have h4 : (n : ℝ) ^ n = 2 ^ n * (n / 2 : ℝ) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h4] at h3
  have h5 : (2 : ℝ) ^ n ≤ (n + 1) * (n.choose m : ℝ) * exp ((2 * (m : ℝ) - n) ^ 2 / n) := by
    have h6 : (2 : ℝ) ^ n * (n / 2 : ℝ) ^ n ≤
        (n + 1) * (n.choose m : ℝ) * exp ((2 * (m : ℝ) - n) ^ 2 / n) * (n / 2 : ℝ) ^ n := by
      calc (2 : ℝ) ^ n * (n / 2 : ℝ) ^ n ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_right h6 hhalf
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact h5

end Lemmata.CommonInfoUDISJ
