module

public import Lemmata.AverageCaseSTAB.Proof.Special

@[expose] public section

/-!
# Corollary 4.5: the two ends of the range

The edge probability `(ln n) ^ (6 + ε) / n`, from part (iii) of Main Theorem 4.4 with
`δ = (ln n) ^ (-ε/20)`, and the edge probability `δ / ln n`, from part (i).
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

universe u

namespace Proof

/-- **Corollary 4.5, (17).** For `ε > 0` and `p = (ln n) ^ (6 + ε) / n` the formulation
complexity of the stable set problem of the random graph is below
`(3/2) ^ ((ln n) ^ (1 + ε/5))` with probability tending to zero. -/
theorem special_polylog (ε : ℝ) (hε0 : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V →
        (p : ℝ) = Real.log (Fintype.card V) ^ (6 + ε) / (Fintype.card V : ℝ) →
          (SimpleGraph.binomialRandom V p).real
              {G | fcIndependentSet G 1 <
                (⌈(3 / 2 : ℝ) ^ (Real.log (Fintype.card V) ^ (1 + ε / 5))⌉₊ : ℕ∞)} ≤ η := by
  obtain ⟨C, n₀, h⟩ := random_sparse.{u} 1 one_pos
  have ha0 : 0 < 18 + 3 * ε := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge_log 2
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge_log_rpow (show 0 < 2 * ε / 5 by positivity) (max C 0 / η)
  refine ⟨max (max n₀ ⌈(18 + 3 * ε) ^ (18 + 3 * ε)⌉₊) (max n₁ n₂), ?_⟩
  intro V _ _ p hn hp
  have hnn₀ : n₀ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hna : (18 + 3 * ε) ^ (18 + 3 * ε) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  have hL2 : 2 ≤ Real.log (Fintype.card V) :=
    hn₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hLη : max C 0 / η ≤ Real.log (Fintype.card V) ^ (2 * ε / 5) :=
    hn₂ _ (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hL0 : 0 < Real.log (Fintype.card V) := by linarith
  have hn1 : (1 : ℝ) < Fintype.card V := by
    by_contra hle
    have := Real.log_nonpos (Nat.cast_nonneg _) (not_lt.mp hle)
    linarith
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  -- a power of the logarithm against the square
  have hLa : Real.log (Fintype.card V) ^ (18 + 3 * ε) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : Real.log (Fintype.card V) ≤
        (Fintype.card V : ℝ) ^ (1 / (18 + 3 * ε)) / (1 / (18 + 3 * ε)) :=
      Real.log_le_rpow_div hn0.le (by positivity)
    have h2 := Real.rpow_le_rpow hL0.le h1 ha0.le
    have h3 : ((Fintype.card V : ℝ) ^ (1 / (18 + 3 * ε)) / (1 / (18 + 3 * ε))) ^ (18 + 3 * ε) =
        (Fintype.card V : ℝ) * (18 + 3 * ε) ^ (18 + 3 * ε) := by
      rw [div_div_eq_mul_div, div_one, Real.mul_rpow (Real.rpow_nonneg hn0.le _) ha0.le,
        ← Real.rpow_mul hn0.le, one_div_mul_cancel ha0.ne', Real.rpow_one]
    rw [h3] at h2
    nlinarith
  have hp0 : 0 < (p : ℝ) := by
    rw [hp]
    exact div_pos (Real.rpow_pos_of_pos hL0 _) hn0
  have hpc : (p : ℝ) ^ 3 * (Fintype.card V : ℝ) ≤ 1 ^ 3 := by
    have e : (Real.log (Fintype.card V) ^ (6 + ε)) ^ 3 =
        Real.log (Fintype.card V) ^ (18 + 3 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    rw [hp, one_pow, div_pow, e, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hp1 : (p : ℝ) < 1 := by
    by_contra hge
    have h1 : 1 ≤ (p : ℝ) ^ 3 := one_le_pow₀ (not_lt.mp hge)
    nlinarith
  have hlp0 : 0 < Real.log (1 / (p : ℝ)) :=
    Real.log_pos (by
      rw [lt_div_iff₀ hp0]
      linarith)
  have hlpL : Real.log (1 / (p : ℝ)) ≤ Real.log (Fintype.card V) := by
    have h1 : 1 ≤ Real.log (Fintype.card V) ^ (6 + ε) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : 1 / (p : ℝ) ≤ Fintype.card V := by
      rw [hp, one_div_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact Real.log_le_log (by positivity) h2
  have hδ0 : 0 < Real.log (Fintype.card V) ^ (-(ε / 20)) := Real.rpow_pos_of_pos hL0 _
  have hδ1 : Real.log (Fintype.card V) ^ (-(ε / 20)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hmain := h (V := V) p _ hnn₀ hp0 hpc hδ0 hδ1
  have hpn : (p : ℝ) * Fintype.card V = Real.log (Fintype.card V) ^ (6 + ε) := by
    rw [hp]
    field_simp
  have hexp : Real.log (Fintype.card V) ^ (1 + ε / 5) ≤
      Real.log (Fintype.card V) ^ (-(ε / 20)) *
        Real.sqrt (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ))) := by
    rw [hpn, sqrt_rpow hL0.le]
    have h1 : Real.log (Fintype.card V) ^ ((6 + ε) / 2 - 1) ≤
        Real.log (Fintype.card V) ^ ((6 + ε) / 2) / Real.log (1 / (p : ℝ)) := by
      rw [Real.rpow_sub hL0, Real.rpow_one]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hlp0 hlpL
    have h2 := Real.sqrt_le_sqrt h1
    rw [sqrt_rpow hL0.le] at h2
    calc Real.log (Fintype.card V) ^ (1 + ε / 5)
        = Real.log (Fintype.card V) ^ (-(ε / 20)) *
            Real.log (Fintype.card V) ^ (((6 + ε) / 2 - 1) / 2) := by
          rw [← Real.rpow_add hL0]
          congr 1
          ring
      _ ≤ Real.log (Fintype.card V) ^ (-(ε / 20)) *
            Real.sqrt (Real.log (Fintype.card V) ^ ((6 + ε) / 2) / Real.log (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hδ0.le
  refine (prob_mono_ceil p
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)).trans (hmain.trans ?_)
  have hδ8 : (Real.log (Fintype.card V) ^ (-(ε / 20))) ^ 8 =
      (Real.log (Fintype.card V) ^ (2 * ε / 5))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
    congr 1
    push_cast
    ring
  rw [hδ8]
  have hpos : 0 < Real.log (Fintype.card V) ^ (2 * ε / 5) := Real.rpow_pos_of_pos hL0 _
  rw [div_le_iff₀ hη] at hLη
  calc C * (Real.log (Fintype.card V) ^ (2 * ε / 5))⁻¹
      ≤ max C 0 * (Real.log (Fintype.card V) ^ (2 * ε / 5))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ η := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]
        linarith

/-- **Corollary 4.5, (18).** For `δ > 0`, `0 < c < √2` and `p = δ / ln n` the formulation
complexity of the stable set problem of the random graph is below `n ^ (c ln (3/2) / √δ)` with
probability tending to zero. -/
theorem special_log (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc0 : 0 < c) (hc : c < Real.sqrt 2) (η : ℝ)
    (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = δ / Real.log (Fintype.card V) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(Fintype.card V : ℝ) ^
              (c * Real.log (3 / 2) / Real.sqrt δ)⌉₊ : ℕ∞)} ≤ η := by
  obtain ⟨c', hc', hc'2⟩ := exists_between hc
  have hc'0 : 0 < c' := hc0.trans hc'
  have hθ0 : 0 < (c / c') ^ 2 := by positivity
  have hθ1 : (c / c') ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hc'0).mpr hc') two_ne_zero
  have hθc : c ^ 2 = (c / c') ^ 2 * c' ^ 2 := by
    field_simp
  obtain ⟨M₀, hM⟩ := random_dense.{u} c' hc'0 hc'2 η hη
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge_rpow hθ0 M₀
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge_rpow (show 0 < (1 - (c / c') ^ 2) / 8 by linarith)
    (8 / ((1 - (c / c') ^ 2) * δ))
  refine ⟨max 2 (max n₁ n₂), ?_⟩
  intro V _ _ p hn hp
  have hn2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hL0 : 0 < Real.log (Fintype.card V) := Real.log_pos hn1
  have hp0 : 0 < (p : ℝ) := by
    rw [hp]
    positivity
  -- the logarithm against a small power
  have hLs : Real.log (Fintype.card V) ≤
      δ * (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 4) := by
    have h1 : Real.log (Fintype.card V) ≤
        (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) / ((1 - (c / c') ^ 2) / 8) :=
      Real.log_le_rpow_div hn0.le (by linarith)
    have h2 := hn₂ _ (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have h3 : (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 4) =
        (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) *
          (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hy0 : 0 < (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) := Real.rpow_pos_of_pos hn0 _
    have h4 : (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) / ((1 - (c / c') ^ 2) / 8) =
        (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) * (8 / (1 - (c / c') ^ 2)) := by
      field_simp
    have h5 : 8 / (1 - (c / c') ^ 2) ≤
        δ * (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) := by
      rw [div_le_iff₀ (by nlinarith)] at h2
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [h3]
    calc Real.log (Fintype.card V)
        ≤ (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) * (8 / (1 - (c / c') ^ 2)) :=
          h1.trans_eq h4
      _ ≤ (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) *
            (δ * (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8)) :=
          mul_le_mul_of_nonneg_left h5 hy0.le
      _ = δ * ((Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8) *
            (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 8)) := by ring
  -- `n p⁴ ≥ n ^ θ`
  have hNp : (Fintype.card V : ℝ) ^ ((c / c') ^ 2) ≤ (Fintype.card V : ℝ) * (p : ℝ) ^ 4 := by
    have h1 : (Real.log (Fintype.card V) / δ) ^ 4 ≤
        (Fintype.card V : ℝ) ^ (1 - (c / c') ^ 2) := by
      have h2 : Real.log (Fintype.card V) / δ ≤
          (Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 4) := by
        rw [div_le_iff₀ hδ]
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 4
      rw [← Real.rpow_natCast ((Fintype.card V : ℝ) ^ ((1 - (c / c') ^ 2) / 4)) 4,
        ← Real.rpow_mul hn0.le] at h3
      refine h3.trans (le_of_eq ?_)
      congr 1
      push_cast
      ring
    have h4 : (Fintype.card V : ℝ) ^ ((c / c') ^ 2) *
        (Fintype.card V : ℝ) ^ (1 - (c / c') ^ 2) = (Fintype.card V : ℝ) := by
      rw [← Real.rpow_add hn0]
      simp
    have h5 : (Fintype.card V : ℝ) * (δ / Real.log (Fintype.card V)) ^ 4 =
        (Fintype.card V : ℝ) / (Real.log (Fintype.card V) / δ) ^ 4 := by
      field_simp
    rw [hp, h5, le_div_iff₀ (by positivity)]
    calc (Fintype.card V : ℝ) ^ ((c / c') ^ 2) * (Real.log (Fintype.card V) / δ) ^ 4
        ≤ (Fintype.card V : ℝ) ^ ((c / c') ^ 2) * (Fintype.card V : ℝ) ^ (1 - (c / c') ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn0.le _)
      _ = (Fintype.card V : ℝ) := h4
  have hmain := hM (V := V) p
    ((hn₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hn)).trans hNp)
  have hlogN : (c / c') ^ 2 * Real.log (Fintype.card V) ≤
      Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) := by
    rw [← Real.log_rpow hn0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hNp
  -- the exponents
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hexp : c * Real.log (Fintype.card V) / Real.sqrt δ ≤
      c' * Real.sqrt (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) := by
    have h1 : (c * Real.log (Fintype.card V) / Real.sqrt δ) ^ 2 ≤
        c' ^ 2 * (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) := by
      have e : c' ^ 2 * (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)) =
          c' ^ 2 * Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) *
            Real.log (Fintype.card V) / δ := by
        rw [hp]
        field_simp
      rw [e, div_pow, mul_pow, Real.sq_sqrt hδ.le, div_le_div_iff_of_pos_right hδ, hθc]
      have h2 : (c / c') ^ 2 * c' ^ 2 * Real.log (Fintype.card V) ^ 2 =
          c' ^ 2 * ((c / c') ^ 2 * Real.log (Fintype.card V)) * Real.log (Fintype.card V) := by
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogN (sq_nonneg _)) hL0.le
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc'0.le] at h2
  have hB : (Fintype.card V : ℝ) ^ (c * Real.log (3 / 2) / Real.sqrt δ) ≤
      (3 / 2 : ℝ) ^ (c' * Real.sqrt
        (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    refine Real.exp_le_exp.mpr ?_
    have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    calc Real.log (Fintype.card V) * (c * Real.log (3 / 2) / Real.sqrt δ)
        = Real.log (3 / 2) * (c * Real.log (Fintype.card V) / Real.sqrt δ) := by ring
      _ ≤ Real.log (3 / 2) * (c' * Real.sqrt
            (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp hl32.le
  exact (prob_mono_ceil p hB).trans hmain

end Proof

end Lemmata.AverageCaseSTAB
