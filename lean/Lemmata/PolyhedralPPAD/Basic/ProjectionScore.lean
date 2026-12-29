module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ported from `exploration/verification/Projection.lean` (namespace `SparseCCE` renamed to `Lemmata.PolyhedralPPAD.Score`).
The statements are unchanged. -/
open Finset
open scoped RealInnerProductSpace

/-! Analytic part of the one-visit argument in core/score.tex.
All assertions hold in the Hilbert space with the paper's normalized norm. -/
namespace Lemmata.PolyhedralPPAD.Score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Shortfall in the projection score, before multiplication by the weight. -/
def loss (x t : E) (h : ℝ) (z : E) : ℝ :=
  ‖x + t - z‖ ^ 2 + 2 * (h - ⟪x,t⟫)

lemma loss_exact (x z : E) :
    loss x (z-x) ⟪x,z-x⟫ z = 0 := by
  simp [loss]

lemma loss_nonneg {x t : E} {h : ℝ} (z : E) (hx : ⟪x,t⟫ ≤ h) :
    0 ≤ loss x t h z := by
  unfold loss
  linarith [sq_nonneg ‖x + t - z‖]

lemma loss_lower {x t z r : E} {h : ℝ} (hr : ⟪r,t⟫ ≤ h)
    (hp : ⟪x-r,z-r⟫ ≤ 0) : ‖x-r‖ ^ 2 ≤ loss x t h z := by
  have ex : x + t - z = (x - r) + (t - (z - r)) := by abel
  unfold loss
  rw [ex, norm_add_sq_real, inner_sub_right, inner_sub_left]
  linarith [sq_nonneg ‖t - (z - r)‖]

lemma pair_bound (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  have h := sq_nonneg ‖a - b‖
  rw [norm_sub_sq_real] at h
  linarith

lemma loss_change {x t : E} {h : ℝ} (z z' : E) (hx : ⟪x,t⟫ ≤ h) :
    loss x t h z' ≤ 2 * loss x t h z + 2 * ‖z-z'‖ ^ 2 := by
  have hp := pair_bound (x+t-z) (z-z')
  rw [sub_add_sub_cancel] at hp
  unfold loss
  linarith

lemma triple_bound (a b d : E) :
    ‖a + b + d‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  have h₁ := sq_nonneg ‖a - b‖
  have h₂ := sq_nonneg ‖a - d‖
  have h₃ := sq_nonneg ‖b - d‖
  rw [norm_sub_sq_real] at h₁ h₂ h₃
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
  linarith

lemma inner_bound (x y : E) : ⟪x,y⟫ ≤ ‖x‖ * ‖y‖ := by
  exact le_trans (le_abs_self _) (by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y)

/-- Convert a small projection residual to the required VI gap, with M y = u. -/
theorem vi_of_near {w y r u : E} {ρ : ℝ}
    (hw : ‖w‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (proj : ⟪w-r,y+u-r⟫ ≤ 0) (near : ‖y-r‖ ≤ ρ/3) : ⟪w-y,u⟫ ≤ ρ := by
  have e : y+u-r = u-(r-y) := by abel
  rw [e, inner_sub_right] at proj
  have h₂ : ‖w-r‖ ≤ 2 := by linarith [norm_sub_le w r]
  have h₁ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (r-y))
  have h₃ := mul_le_mul_of_nonneg_left hu (norm_nonneg (r-y))
  have ha := inner_bound (w-r) (r-y)
  have hb := inner_bound (r-y) u
  rw [norm_sub_rev] at near
  have ew : w-y = (w-r) + (r-y) := by abel
  rw [ew, inner_add_left]
  linarith

end Lemmata.PolyhedralPPAD.Score
