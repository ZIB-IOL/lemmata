module

public import Lemmata.AverageCaseSTAB.Proof.Special

@[expose] public section

/-!
# Corollary 4.5: the edge probability `n ^ (-ε)`

Three special cases of Main Theorem 4.4 for `p = n ^ (-ε)`: `ε < 1/4` in part (i), `ε < 1/3` in
part (ii), and `ε ≥ 1/3` in part (iii) with `δ = √(ε / ln n)`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

universe u

namespace Proof

/-- **Corollary 4.5, (14).** For `ε < 1/4` and `p = n ^ (-ε)` the formulation complexity of the
stable set problem of the random graph is below `(3/2) ^ √((1 - 4 ε) n ^ ε ln n)` with
probability tending to zero. -/
theorem special_dense (ε : ℝ) (hε : ε < 1 / 4) (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = (Fintype.card V : ℝ) ^ (-ε) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ Real.sqrt
              ((1 - 4 * ε) * (Fintype.card V : ℝ) ^ ε * Real.log (Fintype.card V))⌉₊ : ℕ∞)} ≤
          η := by
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨M₀, hM⟩ := random_dense.{u} 1 one_pos h2 η hη
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge_rpow (show 0 < 1 - 4 * ε by linarith) M₀
  refine ⟨max 1 n₁, ?_⟩
  intro V _ _ p hn hp
  have hn1 : 1 ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
  have hNp : (Fintype.card V : ℝ) * (p : ℝ) ^ 4 = (Fintype.card V : ℝ) ^ (1 - 4 * ε) := by
    rw [hp, mul_rpow_neg_pow hn0]
    norm_num
  have h := hM (V := V) p (by
    rw [hNp]
    exact hn₁ _ ((le_max_right _ _).trans hn))
  have e : Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ) =
      (1 - 4 * ε) * (Fintype.card V : ℝ) ^ ε * Real.log (Fintype.card V) := by
    rw [hNp, Real.log_rpow hn0, hp, Real.rpow_neg hn0.le]
    field_simp
  rwa [one_mul, e] at h

/-- **Corollary 4.5, (15).** For `0 < ε < 1/3` and `p = n ^ (-ε)` the formulation complexity of
the stable set problem of the random graph is below `(3/2) ^ (n ^ (ε/2) / √(ε ln n))` with
probability tending to zero. -/
theorem special_middle (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 3) (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = (Fintype.card V : ℝ) ^ (-ε) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ ((Fintype.card V : ℝ) ^ (ε / 2) /
              Real.sqrt (ε * Real.log (Fintype.card V)))⌉₊ : ℕ∞)} ≤ η := by
  obtain ⟨C, p₀, hp₀, h⟩ := random_middle.{u}
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge_rpow hε0 (1 / p₀)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge_rpow (show 0 < 1 - 3 * ε by linarith) (max 1 (C / η))
  refine ⟨max 2 (max n₁ n₂), ?_⟩
  intro V _ _ p hn hp
  have hn2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlog : 0 < Real.log (Fintype.card V) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hp0 : 0 < (p : ℝ) := by
    rw [hp]
    exact Real.rpow_pos_of_pos hn0 _
  have hpp : (p : ℝ) ≤ p₀ := by
    have h1 := hn₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [hp, Real.rpow_neg hn0.le, ← one_div]
    rw [div_le_iff₀ hp₀] at h1
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    linarith
  have hNp : (Fintype.card V : ℝ) * (p : ℝ) ^ 3 = (Fintype.card V : ℝ) ^ (1 - 3 * ε) := by
    rw [hp, mul_rpow_neg_pow hn0]
    norm_num
  have hmain := h (V := V) p (by omega) hp0 hpp
  have hs : 0 < Real.sqrt (ε * Real.log (Fintype.card V)) :=
    Real.sqrt_pos.mpr (mul_pos hε0 hlog)
  have e : 1 / Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ))) =
      (Fintype.card V : ℝ) ^ (ε / 2) / Real.sqrt (ε * Real.log (Fintype.card V)) := by
    rw [hp, log_inv_rpow_neg hn0, Real.sqrt_mul (Real.rpow_nonneg hn0.le _),
      sqrt_rpow hn0.le, show -ε / 2 = -(ε / 2) by ring, Real.rpow_neg hn0.le]
    have hpos : 0 < (Fintype.card V : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn0 _
    field_simp
  rw [e, hNp] at hmain
  refine hmain.trans ?_
  have hy := hn₂ _ (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hy1 : 1 ≤ (Fintype.card V : ℝ) ^ (1 - 3 * ε) := (le_max_left _ _).trans hy
  have hyC : C / η ≤ (Fintype.card V : ℝ) ^ (1 - 3 * ε) := (le_max_right _ _).trans hy
  rw [div_le_iff₀ hη] at hyC
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hy1)]

/-- **Corollary 4.5, (16).** For `ε ≥ 1/3` and `p = n ^ (-ε)` the formulation complexity of the
stable set problem of the random graph is below `(3/2) ^ (n ^ ((1 - ε)/4) / ln n)` with
probability tending to zero. -/
theorem special_sparse (ε : ℝ) (hε : 1 / 3 ≤ ε) (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = (Fintype.card V : ℝ) ^ (-ε) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ ((Fintype.card V : ℝ) ^ ((1 - ε) / 4) /
              Real.log (Fintype.card V))⌉₊ : ℕ∞)} ≤ η := by
  have hε0 : 0 < ε := by linarith
  obtain ⟨C, n₀, h⟩ := random_sparse.{u} 1 one_pos
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge_log (max (2 * ε) (max C 0 * ε / η))
  refine ⟨max 2 (max n₀ n₁), ?_⟩
  intro V _ _ p hn hp
  have hn2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hnn₀ : n₀ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hL := hn₁ _ (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hL1 : 2 * ε ≤ Real.log (Fintype.card V) := (le_max_left _ _).trans hL
  have hL2 : max C 0 * ε / η ≤ Real.log (Fintype.card V) := (le_max_right _ _).trans hL
  have hlog : 0 < Real.log (Fintype.card V) := by linarith
  have hp0 : 0 < (p : ℝ) := by
    rw [hp]
    exact Real.rpow_pos_of_pos hn0 _
  have hpc : (p : ℝ) ^ 3 * (Fintype.card V : ℝ) ≤ 1 ^ 3 := by
    rw [mul_comm, hp, mul_rpow_neg_pow hn0, one_pow]
    refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
    push_cast
    linarith
  have hq0 : 0 < ε / Real.log (Fintype.card V) := div_pos hε0 hlog
  have hq1 : ε / Real.log (Fintype.card V) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlog]
    linarith
  have hδ0 : 0 < Real.sqrt (ε / Real.log (Fintype.card V)) := Real.sqrt_pos.mpr hq0
  have hδ1 : Real.sqrt (ε / Real.log (Fintype.card V)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hmain := h (V := V) p _ hnn₀ hp0 hpc hδ0 hδ1
  have e : Real.sqrt (ε / Real.log (Fintype.card V)) *
      Real.sqrt (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ))) =
      (Fintype.card V : ℝ) ^ ((1 - ε) / 4) / Real.log (Fintype.card V) := by
    have hpn : (p : ℝ) * Fintype.card V = (Fintype.card V : ℝ) ^ (1 - ε) := by
      rw [hp, mul_comm, show (1 - ε : ℝ) = 1 + -ε by ring, Real.rpow_add hn0, Real.rpow_one]
    rw [hpn, sqrt_rpow hn0.le, hp, log_inv_rpow_neg hn0, ← Real.sqrt_mul hq0.le]
    have e2 : ε / Real.log (Fintype.card V) * ((Fintype.card V : ℝ) ^ ((1 - ε) / 2) /
        (ε * Real.log (Fintype.card V))) =
        (Fintype.card V : ℝ) ^ ((1 - ε) / 2) / Real.log (Fintype.card V) ^ 2 := by
      field_simp
    rw [e2, Real.sqrt_div (Real.rpow_nonneg hn0.le _), Real.sqrt_sq hlog.le, sqrt_rpow hn0.le]
    congr 2
    ring
  rw [e] at hmain
  refine hmain.trans ?_
  have hδ8 : Real.sqrt (ε / Real.log (Fintype.card V)) ^ 8 =
      (ε / Real.log (Fintype.card V)) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt hq0.le]
  rw [hδ8]
  have h4 : (ε / Real.log (Fintype.card V)) ^ 4 ≤ ε / Real.log (Fintype.card V) := by
    calc (ε / Real.log (Fintype.card V)) ^ 4
        = ε / Real.log (Fintype.card V) * (ε / Real.log (Fintype.card V)) ^ 3 := by ring
      _ ≤ ε / Real.log (Fintype.card V) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le (by linarith)) hq0.le
      _ = ε / Real.log (Fintype.card V) := mul_one _
  have hK : max C 0 * (ε / Real.log (Fintype.card V)) ≤ η := by
    rw [div_le_iff₀ hη] at hL2
    rw [← mul_div_assoc, div_le_iff₀ hlog]
    linarith
  calc C * (ε / Real.log (Fintype.card V)) ^ 4
      ≤ max C 0 * (ε / Real.log (Fintype.card V)) ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0.le _)
    _ ≤ max C 0 * (ε / Real.log (Fintype.card V)) :=
        mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
    _ ≤ η := hK

end Proof

end Lemmata.AverageCaseSTAB
