module

public import Lemmata.RollingBallRegret.Unknown.Room
public import Lemmata.RollingBallRegret.Unknown.Tracking
public import Mathlib.Tactic

/-! Advancing a shared block target. At the top the support halfspace
replaces a direct comparison with the virtual core. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Refresh
open scoped RealInnerProductSpace
variable {n : ℕ} {a b ρ B P : ℝ} {x y u g G H H' : Space n}

noncomputable def radius (a ρ : ℝ) := a * (1 - ρ / 4)

noncomputable def blockTarget (a ρ B : ℝ) (x H : Space n) :=
  x + radius a ρ • ball B H

/-- At the finer level the unspent support deficit increases by at least
one eighth of the new active radius times the true deficit. -/
theorem room_increment (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hB : 0 < B)
    (hH : 512 * ‖H - G‖ ≤ ρ * B) (hH' : 512 * ‖H' - G‖ ≤ 2 * ρ * B)
    (hu : ‖u‖ = 1) :
    a * ρ / 8 * (1 - ⟪u,ball B G⟫) ≤
      radius a ρ * (1 - ⟪u,ball B H⟫) - radius a (2 * ρ) * (1 - ⟪u,ball B H'⟫) := by
  have hn : 0 ≤ 1 - ⟪u,ball B G⟫ := sub_nonneg.mpr ((real_inner_le_norm ..).trans
    (by simpa [hu] using norm_ball hB G))
  have h₁ := (abs_le.mp (room hB hρ.le (by linarith) hH hu)).1
  have h₂ := (abs_le.mp (room hB (by positivity) (by linarith) hH' hu)).2
  have he (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 2) : 0 ≤ radius a r ∧ radius a r ≤ a := by
    unfold radius
    constructor
    · exact mul_nonneg ha.le (by linarith)
    · exact mul_le_of_le_one_right ha.le (by linarith)
  obtain ⟨hl, hl'⟩ := he ρ hρ.le (by linarith)
  obtain ⟨hp, hp'⟩ := he (2 * ρ) (by positivity) (by linarith)
  have hc := mul_le_mul_of_nonneg_left h₁ hl
  have hd := mul_le_mul_of_nonneg_left h₂ hp
  have hx := mul_le_mul_of_nonneg_right hl' (mul_nonneg hρ.le hn)
  have hy := mul_le_mul_of_nonneg_right hp' (mul_nonneg hρ.le hn)
  unfold radius at hc hd hx hy ⊢
  linarith only [hc, hd, hx, hy, mul_nonneg (mul_pos ha hρ).le hn]

/-- Support estimate from the child and parent targets, before any use of
the oracle score. -/
theorem target_score (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hB : 0 < B)
    (hH : 512 * ‖H - G‖ ≤ ρ * B) (hH' : 512 * ‖H' - G‖ ≤ 2 * ρ * B)
    (hu : ‖u‖ = 1) (x y : Space n) :
    ⟪u,blockTarget a ρ B y H - blockTarget a (2 * ρ) B x H'⟫ ≤
      ρ * (a / 4 + ⟪u,drift x y ρ⟫ - a / 8 * (1 - ⟪u,ball B G⟫)) := by
  have he : ρ * ⟪u,drift x y ρ⟫ = ⟪u,y⟫ - ⟪u,x⟫ := by
    rw [drift, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul,
      inner_sub_right]
  have h := room_increment ha hρ hr hB hH hH' hu
  simp only [blockTarget, inner_sub_right, inner_add_right, real_inner_smul_right]
  unfold radius at h ⊢
  linarith only [h, he]

/-- Below the top, both support gains are nonnegative. -/
theorem finer_score (ha : 0 < a) (hb : 0 ≤ b) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hB : 0 < B)
    (hH : 512 * ‖H - G‖ ≤ ρ * B) (hH' : 512 * ‖H' - G‖ ≤ 2 * ρ * B)
    (hg : ‖g‖ = 1) (hP : 0 ≤ P) (x y : Space n) :
    ⟪g,(2 * b / ρ) • (blockTarget a ρ B y H - blockTarget a (2 * ρ) B x H')⟫ - b * P ≤
      2 * b * (a / 4 + ⟪g,drift x y ρ⟫ - a / 8 * (1 - ⟪g,ball B G⟫)) := by
  rw [real_inner_smul_right]
  apply (sub_le_self _ (mul_nonneg hb hP)).trans
  have h := mul_le_mul_of_nonneg_left (target_score ha hρ hr hB hH hH' hg x y)
    (show 0 ≤ 2 * b / ρ by positivity)
  rwa [← mul_assoc, div_mul_cancel₀ _ hρ.ne'] at h

/-- At the top the actual parent has zero core. The maximum score and
its halfspace permit using `z` instead, as required by the telescope. -/
theorem top_score {z c : Space n} (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 < B)
    (hH : 512 * ‖H - G‖ ≤ B) (hu : ‖u‖ = 1)
    (hmax : ⟪g,blockTarget a 1 B y H - blockTarget a 2 B 0 H⟫ - P / 2 ≤
      ⟪u,blockTarget a 1 B y H - blockTarget a 2 B 0 H - c⟫)
    (hhalf : ⟪u,z - c⟫ ≤ 0) :
    ⟪g,(2 * b) • (blockTarget a 1 B y H - blockTarget a 2 B 0 H)⟫ - b * P ≤
      2 * b * (a / 4 + ⟪u,drift z y 1⟫ - a / 8 * (1 - ⟪u,ball B G⟫)) := by
  have h := target_score ha (ρ := 1) one_pos le_rfl hB (H := H) (H' := H)
    (G := G) (by linarith) (by linarith) hu z y
  rw [one_mul, mul_one] at h
  have he : blockTarget a 1 B y H - blockTarget a 2 B 0 H - c =
      blockTarget a 1 B y H - blockTarget a 2 B z H + (z - c) := by
    unfold blockTarget
    abel
  rw [he, inner_add_right] at hmax
  rw [real_inner_smul_right, show b * P = 2 * b * (P / 2) by ring, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hmax.trans ((add_le_of_nonpos_right hhalf).trans h))
    (by positivity)

end Lemmata.RollingBallRegret.Unknown.Refresh
