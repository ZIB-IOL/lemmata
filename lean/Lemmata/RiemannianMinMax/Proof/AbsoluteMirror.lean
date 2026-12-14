module

public import Lemmata.RiemannianMinMax.AbsoluteDefs

public section

/-! # Scalar parameters and the mirror inequality for absolute Riemacon-SC -/

namespace Lemmata.RiemannianMinMax

open Lemmata.RiemannianAcceleration
open scoped RealInnerProductSpace

/-- The properties of the paper's growth parameter used in the mirror and transport proofs. -/
theorem riemaconSCGrowth_bounds {ξ K : ℝ} (hξ : 1 ≤ ξ) (hK : 9 * ξ ≤ K) :
    let c := riemaconSCGrowth ξ K
    0 < c ∧ 4 * ξ * K * c ^ 2 = 1 ∧ ξ * c ≤ 1 / 6 ∧ c ≤ 1 / 6 := by
  intro c
  have hξ₀ : 0 < ξ := by linarith only [hξ]
  have hK₀ : 0 < K := by linarith only [hK, hξ₀]
  have hroot := Real.sqrt_pos.2 (mul_pos hξ₀ hK₀)
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hroot)
  have hscale : 4 * ξ * K * c ^ 2 = 1 := by
    change 4 * ξ * K * ((2 * Real.sqrt (ξ * K))⁻¹) ^ 2 = 1
    field_simp
    rw [Real.sq_sqrt (mul_nonneg hξ₀.le hK₀.le)]
    ring
  have hsq : (ξ * c) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
    have hb := mul_le_mul_of_nonneg_right hK (mul_nonneg hξ₀.le (sq_nonneg c))
    nlinarith only [hb, hscale]
  have hcap : ξ * c ≤ 1 / 6 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact ⟨hc, hscale, hcap, (le_mul_of_one_le_left hc.le hξ).trans hcap⟩

/-- A simple positive quadratic form bound used after cancellation of the comparator terms. -/
private theorem mirror_quadratic_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v u : V) {A B C K : ℝ} (hK : 0 < K) (hA : 2 * K ≤ A) (hB : 1 / (2 * K) ≤ B)
    (hC : 0 ≤ C) (hC₂ : C ≤ 2) : 0 ≤ A * ‖v‖ ^ 2 + B * ‖u‖ ^ 2 + C * ⟪v, u⟫ := by
  have hy : 0 ≤ 2 * K * ‖v‖ ^ 2 + 1 / (2 * K) * ‖u‖ ^ 2 - 2 * ‖v‖ * ‖u‖ := by
    have hpos : 0 < 2 * K := by positivity
    apply nonneg_of_mul_nonneg_right _ hpos
    have he : (2 * K) * (2 * K * ‖v‖ ^ 2 + 1 / (2 * K) * ‖u‖ ^ 2 - 2 * ‖v‖ * ‖u‖) =
        ((2 * K) * ‖v‖ - ‖u‖) ^ 2 := by field_simp; ring
    rw [he]
    positivity
  have hi := real_inner_le_norm (-v) u
  rw [inner_neg_left, norm_neg] at hi
  have hci := mul_le_mul_of_nonneg_left hi hC
  have hc' := mul_le_mul_of_nonneg_right hC₂ (mul_nonneg (norm_nonneg v) (norm_nonneg u))
  linarith only [hy, hci, hc', mul_le_mul_of_nonneg_right hA (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hB (sq_nonneg ‖u‖)]

/-- The two approximate proximal lower models and the mirror update, normalized by the old mass.
Here `u` is the old carried vector and the log of the preceding output is `-ξc • u`. -/
theorem riemaconSC_tangent_balance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ξ K c : ℝ} (hξ : 1 ≤ ξ) (hK : 9 * ξ ≤ K) (hc : 0 < c)
    (hscale : 4 * ξ * K * c ^ 2 = 1) (hs : ξ * c ≤ 1 / 6) (u v p : V) :
    let l := (-(ξ * c)) • u
    let m := riemaconSCMirror K c u v
    4 * K * ⟪v, l - v⟫ - ‖l - v‖ ^ 2 + c * (4 * K * ⟪v, p - v⟫ - ‖p - v‖ ^ 2) ≤
      2 * dualEnergy ξ u p - 2 * (1 + c) * dualEnergy ξ m p := by
  intro l m
  let s := ξ * c
  let t := 1 + c
  let b := c * (1 + 2 * K)
  let A := t * (4 * K + 1) - ξ * b ^ 2 / t
  let B := s ^ 2 + s / t
  let C := 2 * s * b / t
  have hξ₀ : 0 < ξ := by linarith only [hξ]
  have hK₉ : 9 ≤ K := by linarith only [hξ, hK]
  have hK₀ : 0 < K := by linarith only [hK₉]
  have hs₀ : 0 < s := mul_pos hξ₀ hc
  have hc₆ : c ≤ 1 / 6 := (le_mul_of_one_le_left hc.le hξ).trans hs
  have ht₁ : 1 ≤ t := le_add_of_nonneg_right hc.le
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  have ht₂ : t ≤ 2 := by dsimp [t]; linarith only [hc₆]
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hξb : ξ * b ^ 2 ≤ 2 * K := by
    have hsc : ξ * c ^ 2 = 1 / (4 * K) := by
      rw [eq_div_iff (by positivity)]
      linarith only [hscale]
    have he : ξ * b ^ 2 = K + 1 + 1 / (4 * K) := by
      dsimp [b]
      rw [mul_pow, ← mul_assoc, hsc]
      field_simp
      ring
    rw [he]
    have hq : 1 / (4 * K) ≤ (1 : ℝ) := (div_le_one (by positivity)).mpr (by linarith only [hK₉])
    linarith only [hK₉, hq]
  have hA : 2 * K ≤ A := by
    have h₁ := mul_le_mul_of_nonneg_right ht₁ (by positivity : 0 ≤ 4 * K + 1)
    have h₂ := (div_le_self (mul_nonneg hξ₀.le (sq_nonneg b)) ht₁).trans hξb
    dsimp only [A]
    linarith only [h₁, h₂, hK₀]
  have hKs : 1 ≤ K * s := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * c by positivity)
    have hh : 4 * c * (K * s) = 1 := by dsimp [s]; linarith only [hscale]
    rw [hh]
    linarith only [hc₆]
  have hB : 1 / (2 * K) ≤ B := by
    have h₁ : 1 / (2 * K) ≤ s / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hKs]
    have h₂ : s / 2 ≤ s / t := div_le_div_of_nonneg_left hs₀.le ht ht₂
    dsimp only [B]
    linarith only [h₁, h₂, sq_nonneg s]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₂ : C ≤ 2 := by
    have he : 2 * s * b = 1 + 2 * s * c := by dsimp [s, b]; linarith only [hscale]
    have hsc := mul_le_mul hs hc₆ hc.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
    dsimp only [C]
    rw [he, div_le_iff₀ ht]
    linarith only [hsc, ht₁]
  have h := mirror_quadratic_nonneg v u hK₀ hA hB hC hC₂
  have he : 2 * dualEnergy ξ u p - 2 * (1 + c) * dualEnergy ξ m p -
      (4 * K * ⟪v, l - v⟫ - ‖l - v‖ ^ 2 + c * (4 * K * ⟪v, p - v⟫ - ‖p - v‖ ^ 2)) =
      A * ‖v‖ ^ 2 + B * ‖u‖ ^ 2 + C * ⟪v, u⟫ := by
    dsimp only [m, l, A, B, C, t, s, b, riemaconSCMirror, dualEnergy]
    simp only [norm_sub_sq_real, norm_smul, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm u v, real_inner_comm p v]
    field_simp
    ring
  linarith only [h, he]

end Lemmata.RiemannianMinMax
