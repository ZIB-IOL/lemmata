module

public import Lemmata.AverageCaseSTAB.Proof.Estimates
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Main Theorem 4.4, part (i)

The range of large `p`. The gadget has `ℓ = 0`, so `t²` vertices, and `t = ⌈c x⌉ + 3` with
`x = √(L / p)` and `L = ln (n p⁴)`. For small `p` the ratio of the second moment lemma is at
most `c₁⁴ L² e ^ (-κ L / 2)` for a `c₁` between `c` and `√2` and a `κ > 0`, which tends to zero.
For the other `p` the bound of the theorem is below the number of vertices.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

universe u

/-- The polynomial factor against the exponential: `2 a L⁴ e ^ (-κ L) ≤ η` for large `L`. -/
theorem dense_tail {a κ η L : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hη : 0 < η) (hL : 0 < L)
    (h : 240 * a / (κ ^ 5 * η) ≤ L) : 2 * a * L ^ 4 * Real.exp (-(κ * L)) ≤ η := by
  have h1 := Real.pow_div_factorial_le_exp (x := κ * L) (by positivity) 5
  have h5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h5] at h1
  have hpos : 0 < (κ * L) ^ 5 := by positivity
  have hexp : Real.exp (-(κ * L)) ≤ 120 / (κ * L) ^ 5 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos]
    rw [div_le_iff₀ (by norm_num)] at h1
    linarith
  have h2 : 240 * a ≤ L * (κ ^ 5 * η) := by
    rwa [div_le_iff₀ (by positivity)] at h
  calc 2 * a * L ^ 4 * Real.exp (-(κ * L)) ≤ 2 * a * L ^ 4 * (120 / (κ * L) ^ 5) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 240 * a / (κ ^ 5 * L) := by
        field_simp
        ring
    _ ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- The ratio of the second moment lemma for the gadget with `ℓ = 0` and `t² ≤ c₁² L / p`,
where `n p⁴ = e ^ L` and `c₁² (1 + 2 p) ≤ 2 - κ`. -/
theorem dense_ratio {n t : ℕ} {p c₁ κ L : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hL : 0 ≤ L)
    (hN : (n : ℝ) * p ^ 4 = Real.exp L) (ht : (t : ℝ) ^ 2 ≤ c₁ ^ 2 * L / p)
    (hκ : c₁ ^ 2 * (1 + 2 * p) ≤ 2 - κ) :
    existenceRatio n (t + (0 + 1) * (t * (t - 1))) (2 + 1 / (((0 : ℕ) : ℝ) + 1)) p ≤
      c₁ ^ 4 * L ^ 2 * Real.exp (-(κ * L / 2)) := by
  have hv : ((t + (0 + 1) * (t * (t - 1)) : ℕ) : ℝ) ≤ c₁ ^ 2 * L / p := by
    have h1 : ((t + (0 + 1) * (t * (t - 1)) : ℕ) : ℝ) ≤ (((0 + 1) * t ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast gadget_card_le t 0
    refine h1.trans (le_trans (le_of_eq ?_) ht)
    push_cast
    ring
  have hg := existenceRatio_le (n := n) hp0 hp hv (rpow_neg_le_inv_sq hp0 (by linarith))
  have hn : (n : ℝ) = Real.exp L / p ^ 4 := by
    rw [← hN]
    field_simp
  have hexp : Real.exp (c₁ ^ 2 * L / p * (p * (1 + 2 * p)) / 2) ≤
      Real.exp ((2 - κ) * L / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have e : c₁ ^ 2 * L / p * (p * (1 + 2 * p)) / 2 = c₁ ^ 2 * (1 + 2 * p) * L / 2 := by
      field_simp
    rw [e]
    nlinarith
  refine hg.trans ?_
  rw [hn]
  have hE : 0 < Real.exp L := Real.exp_pos _
  calc (c₁ ^ 2 * L / p) ^ 2 * (1 / p ^ 2) * Real.exp (c₁ ^ 2 * L / p * (p * (1 + 2 * p)) / 2) /
        (Real.exp L / p ^ 4)
      ≤ (c₁ ^ 2 * L / p) ^ 2 * (1 / p ^ 2) * Real.exp ((2 - κ) * L / 2) /
        (Real.exp L / p ^ 4) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
          (by positivity)
    _ = c₁ ^ 4 * L ^ 2 * (Real.exp ((2 - κ) * L / 2) / Real.exp L) := by
        field_simp
    _ = c₁ ^ 4 * L ^ 2 * Real.exp (-(κ * L / 2)) := by
        rw [← Real.exp_sub]
        congr 2
        ring

namespace Proof

/-- **Main Theorem 4.4 (i).** For `0 < c < √2` and `η > 0` there is `M₀` such that for
`n p⁴ ≥ M₀` the formulation complexity of the stable set problem of the random graph is below
`(3/2) ^ (c √(ln (n p⁴) / p))` with probability at most `η`. -/
theorem random_dense (c : ℝ) (hc0 : 0 < c) (hc : c < Real.sqrt 2) (η : ℝ) (hη : 0 < η) :
    ∃ M₀ : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      M₀ ≤ (Fintype.card V : ℝ) * (p : ℝ) ^ 4 →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (c * Real.sqrt
              (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)))⌉₊ : ℕ∞)} ≤ η := by
  -- the constants
  obtain ⟨c₁, hc₁, hc₁2⟩ : ∃ c₁ : ℝ, c < c₁ ∧ c₁ < Real.sqrt 2 := exists_between hc
  have hc₁0 : 0 < c₁ := hc0.trans hc₁
  have hc₁sq : c₁ ^ 2 < 2 := by
    have h := pow_lt_pow_left₀ hc₁2 hc₁0.le (two_ne_zero)
    rwa [Real.sq_sqrt (by norm_num)] at h
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ = (2 - c₁ ^ 2) / 2 := ⟨_, by linarith, rfl⟩
  obtain ⟨ε₀, hε0, hε1, hε2⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ c₁ ^ 2 * (2 * ε₀) ≤ κ := by
    refine ⟨min (1 / 2) (κ / (2 * c₁ ^ 2)), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (κ / (2 * c₁ ^ 2)) ≤ κ / (2 * c₁ ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨Real.exp (max (max 1 (16 / (c₁ - c) ^ 2))
    (max (240 * c₁ ^ 8 / (κ ^ 5 * η)) (c ^ 2 / (4 * ε₀)))), ?_⟩
  intro V _ _ p hM
  have hN0 : 0 < (Fintype.card V : ℝ) * (p : ℝ) ^ 4 := lt_of_lt_of_le (Real.exp_pos _) hM
  have hp00 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hp0 : 0 < (p : ℝ) := by
    rcases hp00.eq_or_lt with h | h
    · rw [← h] at hN0
      norm_num at hN0
    · exact h
  have hn0 : (0 : ℝ) < Fintype.card V := by
    by_contra hneg
    have : (Fintype.card V : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [this] at hN0
    norm_num at hN0
  have hn : 0 < Fintype.card V := by exact_mod_cast hn0
  -- the logarithm
  have hL := (Real.le_log_iff_exp_le hN0).mpr hM
  have hL1 : 1 ≤ Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLa : 16 / (c₁ - c) ^ 2 ≤ Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLb : 240 * c₁ ^ 8 / (κ ^ 5 * η) ≤ Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLc : c ^ 2 / (4 * ε₀) ≤ Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) := by linarith
  have hLn : Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) ≤ Real.log (Fintype.card V) := by
    refine Real.log_le_log hN0 ?_
    have : (p : ℝ) ^ 4 ≤ 1 := pow_le_one₀ hp00 hp1
    nlinarith
  have hx2 : Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) ^ 2 =
      Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ) :=
    Real.sq_sqrt (div_nonneg hL0.le hp0.le)
  have hx0 : 0 ≤ Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) :=
    Real.sqrt_nonneg _
  rcases lt_or_ge ε₀ (p : ℝ) with hlarge | hsmall
  · -- the bound is at most the number of vertices
    have hlogn : 0 ≤ Real.log (Fintype.card V) := hL0.le.trans hLn
    have h1 : (c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) / 2) ^ 2 ≤
        Real.log (Fintype.card V) ^ 2 := by
      have e : (c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) / 2) ^ 2 =
          c ^ 2 / 4 * (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) := by
        rw [div_pow, mul_pow, hx2]
        ring
      rw [e]
      have h2 : Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ) ≤
          Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / ε₀ :=
        div_le_div_of_nonneg_left hL0.le hε0 hlarge.le
      have h3 : c ^ 2 / 4 * (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / ε₀) =
          c ^ 2 / (4 * ε₀) * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) := by
        field_simp
      calc c ^ 2 / 4 * (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))
          ≤ c ^ 2 / 4 * (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / ε₀) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c ^ 2 / (4 * ε₀) * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) := h3
        _ ≤ Real.log (Fintype.card V) * Real.log (Fintype.card V) :=
            mul_le_mul (hLc.trans hLn) hLn hL0.le hlogn
        _ = Real.log (Fintype.card V) ^ 2 := by ring
    have h4 : c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) / 2 ≤
        Real.log (Fintype.card V) :=
      (pow_le_pow_iff_left₀ (by positivity) hlogn two_ne_zero).mp h1
    have h5 : Real.log (3 / 2) ≤ 1 / 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have hB : (3 / 2 : ℝ) ^ (c * Real.sqrt
        (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))) ≤ (Fintype.card V : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.le_log_iff_exp_le hn0]
      have h6 : 0 ≤ c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) :=
        mul_nonneg hc0.le hx0
      nlinarith
    rw [prob_eq_zero_of_le_card p hB]
    exact hη.le
  · -- the gadget with `ℓ = 0`
    have hp12 : (p : ℝ) ≤ 1 / 2 := hsmall.trans hε1
    have hp1' : (p : ℝ) < 1 := by linarith
    have hcc : 0 < c₁ - c := sub_pos.mpr hc₁
    have hsqrtL : 4 / (c₁ - c) ≤ Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4)) := by
      rw [Real.le_sqrt (by positivity) hL0.le, div_pow]
      norm_num
      exact hLa
    have hx : Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4)) ≤
        Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ hp0]
      nlinarith
    have hx4 : c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) + 4 ≤
        c₁ * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) := by
      have h1 := hsqrtL.trans hx
      rw [div_le_iff₀ hcc] at h1
      nlinarith
    have hcx0 : 0 ≤ c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) :=
      mul_nonneg hc0.le hx0
    have ht : ((⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3 :
        ℕ) : ℝ) ^ 2 ≤ c₁ ^ 2 * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ) := by
      have h1 := (ceil_add_three_le hcx0).trans hx4
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      rw [mul_pow, hx2] at h2
      refine h2.trans (le_of_eq ?_)
      ring
    have hκ' : c₁ ^ 2 * (1 + 2 * (p : ℝ)) ≤ 2 - κ := by
      have h1 : c₁ ^ 2 * (2 * (p : ℝ)) ≤ c₁ ^ 2 * (2 * ε₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      rw [hκ] at hε2 ⊢
      linarith
    have hNexp : (Fintype.card V : ℝ) * (p : ℝ) ^ 4 =
        Real.exp (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4)) := (Real.exp_log hN0).symm
    have hg := dense_ratio (n := Fintype.card V) hp0 hp12 hL0.le hNexp ht hκ'
    have hg0 := existenceRatio_nonneg (Fintype.card V)
      (⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3 + (0 + 1) *
        ((⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3) *
          (⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3 - 1)))
      (2 + 1 / (((0 : ℕ) : ℝ) + 1)) hp0.le hp1
    have htail := dense_tail (a := c₁ ^ 8) (by positivity) hκ0 hη hL0 hLb
    calc (SimpleGraph.binomialRandom V p).real
          {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (c * Real.sqrt
            (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)))⌉₊ : ℕ∞)}
        ≤ (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (⌈c * Real.sqrt
              (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3) - 2⌉₊ : ℕ∞)} :=
          prob_mono_ceil p (rpow_le_pow_ceil_sub hcx0)
      _ ≤ 2 * existenceRatio (Fintype.card V)
            (⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3 +
              (0 + 1) *
                ((⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ + 3) *
                  (⌈c * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))⌉₊ +
                    3 - 1)))
            (2 + 1 / (((0 : ℕ) : ℝ) + 1)) p ^ 2 :=
          gadget_random_two _ 0 p (by decide) hp0 hp1' hn
      _ ≤ 2 * (c₁ ^ 4 * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) ^ 2 *
            Real.exp (-(κ * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / 2))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hg 2) (by norm_num)
      _ = 2 * c₁ ^ 8 * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) ^ 4 *
            Real.exp (-(κ * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4))) := by
          have e : Real.exp (-(κ * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4))) =
              Real.exp (-(κ * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          rw [e]
          ring
      _ ≤ η := htail

end Proof

end Lemmata.AverageCaseSTAB
