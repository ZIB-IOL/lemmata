module

public import Lemmata.AverageCaseSTAB.Proof.LongPaths

@[expose] public section

/-!
# Main Theorem 4.4, parts (ii) and (iii)

The two ranges of small `p`. In both the gadget has long paths; the target exponent is
`x = 1 / √(p ln (1/p))` in part (ii) and `x = δ √(√(p n) / ln (1/p))` in part (iii).
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

universe u

namespace Proof

/-- **Main Theorem 4.4 (ii).** There are constants `C` and `p₀ > 0` such that for `0 < p ≤ p₀`
the formulation complexity of the stable set problem of the random graph is below
`(3/2) ^ (1 / √(p ln (1/p)))` with probability at most `C / (n p³)²`. -/
theorem random_middle :
    ∃ C p₀ : ℝ, 0 < p₀ ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      0 < Fintype.card V → 0 < (p : ℝ) → (p : ℝ) ≤ p₀ →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^
              (1 / Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ))))⌉₊ : ℕ∞)} ≤
          C / ((Fintype.card V : ℝ) * (p : ℝ) ^ 3) ^ 2 := by
  refine ⟨8 * 10 ^ 8 * Real.exp 200, 1 / 4, by norm_num, ?_⟩
  intro V _ _ p hn hp0 hp
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hL1 := one_le_log_inv hp0 hp
  have hL0 : 0 < Real.log (1 / (p : ℝ)) := by linarith
  have hpL : 0 < (p : ℝ) * Real.log (1 / (p : ℝ)) := mul_pos hp0 hL0
  have hpL1 : (p : ℝ) * Real.log (1 / (p : ℝ)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (p : ℝ) by positivity)
    have h2 : (p : ℝ) * Real.log (1 / (p : ℝ)) ≤ (p : ℝ) * (1 / (p : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h hp0.le
    have h3 : (p : ℝ) * (1 / (p : ℝ) - 1) = 1 - (p : ℝ) := by
      field_simp
    linarith
  have hs0 : 0 < Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ))) := Real.sqrt_pos.mpr hpL
  have hs1 : Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ))) ≤ 1 :=
    (Real.sqrt_le_sqrt hpL1).trans_eq Real.sqrt_one
  have hx1 : 1 ≤ 1 / Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ))) := by
    rw [le_div_iff₀ hs0]
    linarith
  have hx2 : (1 / Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ)))) ^ 2 =
      1 / ((p : ℝ) * Real.log (1 / (p : ℝ))) := by
    rw [one_div_pow, Real.sq_sqrt hpL.le]
  refine (prob_long_paths p hn hp0 hp hx1).trans (le_of_eq ?_)
  rw [hx2]
  have e1 : 100 * Real.log (1 / (p : ℝ)) * (1 / ((p : ℝ) * Real.log (1 / (p : ℝ)))) =
      100 / (p : ℝ) := by
    field_simp
  have e2 : (p : ℝ) * (100 / (p : ℝ)) = 100 := by
    field_simp
  have e3 : Real.exp 200 = Real.exp 100 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e1, e2, e3]
  field_simp
  ring

/-- **Main Theorem 4.4 (iii).** For every `c > 0` there are `C` and `n₀` such that for
`n ≥ n₀`, `0 < p` with `p³ n ≤ c³` and `0 < δ < 1` the formulation complexity of the stable set
problem of the random graph is below `(3/2) ^ (δ √(√(p n) / ln (1/p)))` with probability at
most `C δ⁸`. -/
theorem random_sparse (c : ℝ) (hc : 0 < c) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval) (δ : ℝ),
      n₀ ≤ Fintype.card V → 0 < (p : ℝ) → (p : ℝ) ^ 3 * (Fintype.card V : ℝ) ≤ c ^ 3 →
        0 < δ → δ < 1 →
          (SimpleGraph.binomialRandom V p).real
              {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (δ * Real.sqrt
                (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ))))⌉₊ : ℕ∞)} ≤
            C * δ ^ 8 := by
  refine ⟨8 * 10 ^ 8 * Real.exp (200 * Real.sqrt (c ^ 3)), max 2 ⌈64 * c ^ 3⌉₊, ?_⟩
  intro V _ _ p δ hn hp0 hpc hδ0 hδ1
  have hn2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn64 : 64 * c ^ 3 ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hnpos : 0 < Fintype.card V := by omega
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hnpos
  have hc3 : 0 < c ^ 3 := by positivity
  have hp : (p : ℝ) ≤ 1 / 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (1 / 4 : ℝ) ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hn64 (pow_pos hp0 3).le]
  have hL1 := one_le_log_inv hp0 hp
  have hL0 : 0 < Real.log (1 / (p : ℝ)) := by linarith
  have hC0 : 0 ≤ 8 * 10 ^ 8 * Real.exp (200 * Real.sqrt (c ^ 3)) * δ ^ 8 := by positivity
  have hy0 : 0 ≤ Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ)) :=
    div_nonneg (Real.sqrt_nonneg _) hL0.le
  rcases lt_or_ge (δ * Real.sqrt
    (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ)))) 1 with hx | hx
  · -- the bound is below `3/2`, and the formulation complexity is at least `n ≥ 2`
    have hB : (3 / 2 : ℝ) ^ (δ * Real.sqrt
        (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ)))) ≤
        (Fintype.card V : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (3 / 2 : ℝ)) (by norm_num) hx.le
      rw [Real.rpow_one] at h1
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
      linarith
    rw [prob_eq_zero_of_le_card p hB]
    exact hC0
  · refine (prob_long_paths p hnpos hp0 hp hx).trans ?_
    have hx2 : (δ * Real.sqrt
        (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ)))) ^ 2 =
        δ ^ 2 * (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ))) := by
      rw [mul_pow, Real.sq_sqrt hy0]
    have e1 : 100 * Real.log (1 / (p : ℝ)) *
        (δ ^ 2 * (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ)))) =
        100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V) := by
      field_simp
    rw [hx2, e1]
    have hsq : Real.sqrt ((p : ℝ) * Fintype.card V) ^ 2 = (p : ℝ) * Fintype.card V :=
      Real.sq_sqrt (mul_nonneg hp0.le hn0.le)
    have hpw : (p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ≤
        100 * Real.sqrt (c ^ 3) := by
      have h1 : (p : ℝ) * Real.sqrt ((p : ℝ) * Fintype.card V) =
          Real.sqrt ((p : ℝ) ^ 3 * Fintype.card V) := by
        rw [show (p : ℝ) ^ 3 * (Fintype.card V : ℝ) = (p : ℝ) ^ 2 * ((p : ℝ) * Fintype.card V) by
          ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp0.le]
      have h2 : Real.sqrt ((p : ℝ) ^ 3 * Fintype.card V) ≤ Real.sqrt (c ^ 3) :=
        Real.sqrt_le_sqrt hpc
      have h3 : δ ^ 2 ≤ 1 := by nlinarith
      have h4 : 0 ≤ Real.sqrt (c ^ 3) := Real.sqrt_nonneg _
      calc (p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))
          = 100 * (δ ^ 2 * ((p : ℝ) * Real.sqrt ((p : ℝ) * Fintype.card V))) := by ring
        _ ≤ 100 * (1 * Real.sqrt (c ^ 3)) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul h3 h2 (Real.sqrt_nonneg _) zero_le_one) (by norm_num)
        _ = 100 * Real.sqrt (c ^ 3) := by ring
    have hexp := Real.exp_le_exp.mpr hpw
    have e : (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ^ 2 * (2 / (p : ℝ)) /
        Fintype.card V = 2 * 10 ^ 4 * δ ^ 4 := by
      rw [mul_pow, hsq]
      field_simp
      ring
    have hinner : (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ^ 2 * (2 / (p : ℝ)) *
        Real.exp ((p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))) /
        Fintype.card V ≤ 2 * 10 ^ 4 * δ ^ 4 * Real.exp (100 * Real.sqrt (c ^ 3)) := by
      calc (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ^ 2 * (2 / (p : ℝ)) *
            Real.exp ((p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))) /
            Fintype.card V
          = ((100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ^ 2 * (2 / (p : ℝ)) /
              Fintype.card V) *
            Real.exp ((p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))) := by
            ring
        _ = 2 * 10 ^ 4 * δ ^ 4 *
            Real.exp ((p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))) := by
            rw [e]
        _ ≤ 2 * 10 ^ 4 * δ ^ 4 * Real.exp (100 * Real.sqrt (c ^ 3)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hinner0 : 0 ≤ (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ^ 2 *
        (2 / (p : ℝ)) *
        Real.exp ((p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))) /
        Fintype.card V :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (by norm_num) hp0.le))
        (Real.exp_pos _).le) hn0.le
    have e3 : Real.exp (200 * Real.sqrt (c ^ 3)) = Real.exp (100 * Real.sqrt (c ^ 3)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc 2 * ((100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V)) ^ 2 * (2 / (p : ℝ)) *
          Real.exp ((p : ℝ) * (100 * δ ^ 2 * Real.sqrt ((p : ℝ) * Fintype.card V))) /
          Fintype.card V) ^ 2
        ≤ 2 * (2 * 10 ^ 4 * δ ^ 4 * Real.exp (100 * Real.sqrt (c ^ 3))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinner0 hinner 2) (by norm_num)
      _ = 8 * 10 ^ 8 * Real.exp (200 * Real.sqrt (c ^ 3)) * δ ^ 8 := by
          rw [e3]
          ring

end Proof

end Lemmata.AverageCaseSTAB
