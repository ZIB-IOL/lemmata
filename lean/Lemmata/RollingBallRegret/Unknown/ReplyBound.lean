module

public import Lemmata.RollingBallRegret.Unknown.Functional
public import Mathlib.Tactic

/-! Paying the ball displacement in the common linear functional.
Coordinates here are translated so the radius-24 disk has center zero. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.WindowLoss.Prices
open Finset
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type} [Fintype ι] {F : WindowLoss n ι}
  (p : F.Prices) {a A B h : ℝ} {x v : Space n}

theorem anchor (ha : 0 ≤ a) (hs : 0 ≤ F.σ) :
    ⟪p.normal, (0 : Space n)⟫ ≤ 12 + a + p.slack := by
  have := p.mass_nonneg
  have := F.alpha_nonneg
  rw [inner_zero_right, slack]
  positivity

theorem disk (ha : 0 ≤ a) (hs : 0 ≤ F.σ) (he : ‖F.e‖ = 1)
    (hr : ‖p.R‖ ≤ 3 * F.d) (hα : F.α * F.d ≤ 1 / 8) (hαa : a * (F.α * F.d) ≤ 1 / 8)
    (hx : ‖x‖ ≤ 24) (axial : ⟪F.e, x⟫ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ⟪p.normal, x + a • v⟫ ≤ 12 + a + p.slack := by
  have h1 := (real_inner_le_norm F.e v).trans (by simpa [he] using hv : ‖F.e‖ * ‖v‖ ≤ 1)
  have h2 := (real_inner_le_norm p.R x).trans
    (mul_le_mul hr hx (norm_nonneg x) ((norm_nonneg _).trans hr))
  have h3 := (real_inner_le_norm p.R v).trans
    (mul_le_mul hr hv (norm_nonneg v) ((norm_nonneg _).trans hr))
  have hn := F.alpha_nonneg
  have hh : 0 ≤ p.slack := by unfold slack; have := p.mass_nonneg; positivity
  simp only [normal, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  linarith only [axial, hh, hα, hαa, mul_le_mul_of_nonneg_left h1 ha,
    mul_le_mul_of_nonneg_left h2 hn, mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hn)]

/-- The extra cost of using a tilted normal is quadratic in its transverse
part. This estimate needs no information about how the query was chosen. -/
theorem tilt (he : ‖F.e‖ = 1) (hr : ‖p.R‖ ≤ 3 * F.d) (perp : ⟪F.e, p.R⟫ = 0)
    (hv : ‖v‖ ≤ 1) : ⟪p.normal, v⟫ ≤ 1 + 9 / 2 * F.α ^ 2 * F.d ^ 2 := by
  have hh : ‖p.normal‖ ^ 2 ≤ 1 + F.α ^ 2 * (3 * F.d) ^ 2 := by
    rw [normal, norm_add_sq_real, he, real_inner_smul_right, perp, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg F.alpha_nonneg, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2)
      (sq_nonneg F.α)]
  refine ((real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans ?_
  nlinarith only [hh, sq_nonneg (‖p.normal‖ - 1)]

/-- It suffices to control the transverse functional on the full reply at
low height and on the core point alone at high height. -/
theorem node (ha : 0 ≤ a) (hA : 0 < A) (haA : a ≤ A)
    (he : ‖F.e‖ = 1) (hr : ‖p.R‖ ≤ 3 * F.d) (perp : ⟪F.e, p.R⟫ = 0)
    (coef : A * F.α ≤ 1 / 12) (cost : A * (F.α * B) ≤ 1 / 2)
    (hh : 0 ≤ h) (height : ⟪F.e, x⟫ ≤ 12 - 3 / 4 * (h / A)) (hv : ‖v‖ ≤ 1)
    (core : ⟪p.R, x⟫ ≤ B * h + F.σ / 8 * p.mass)
    (low : h ≤ F.d ^ 2 / 4 → ⟪p.R, x + a • v⟫ ≤ B * h + F.σ / 8 * p.mass) :
    ⟪p.normal, x + a • v⟫ ≤ 12 + a + p.slack := by
  have paid : F.α * (B * h + F.σ / 8 * p.mass) ≤ h / A / 2 + p.slack := by
    unfold slack
    field_simp
    linarith only [mul_le_mul_of_nonneg_right cost hh]
  rcases le_or_gt h (F.d ^ 2 / 4) with small | big
  · have hs := (mul_le_mul_of_nonneg_left (low small) F.alpha_nonneg).trans paid
    have h1 := (real_inner_le_norm F.e v).trans (by simpa [he] using hv : ‖F.e‖ * ‖v‖ ≤ 1)
    rw [normal, inner_add_left, real_inner_smul_left, inner_add_right F.e, real_inner_smul_right]
    linarith only [hs, height, mul_le_mul_of_nonneg_left h1 ha, div_nonneg hh hA.le]
  have high : a * ⟪p.normal, v⟫ ≤ a + h / A / 4 := by
    apply (mul_le_mul_of_nonneg_left (p.tilt he hr perp hv) ha).trans
    have hsq := pow_le_pow_left₀ (mul_nonneg hA.le F.alpha_nonneg) coef 2
    have h1 := mul_le_mul_of_nonneg_right haA (mul_nonneg hA.le (sq_nonneg F.α))
    have h2 : a * A * F.α ^ 2 ≤ 1 / 144 := by nlinarith only [hsq, h1]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg F.d), big, sq_nonneg F.d]
  rw [inner_add_right, real_inner_smul_right, normal, inner_add_left, real_inner_smul_left]
  unfold normal at high
  linarith only [height, high, (mul_le_mul_of_nonneg_left core F.alpha_nonneg).trans paid]

end Lemmata.RollingBallRegret.Unknown.WindowLoss.Prices
