module

public import Lemmata.RollingBallRegret.Unknown.MovingGap
public import Lemmata.RollingBallRegret.Unknown.TagScale
public import Mathlib.Tactic

/-! A winning moving node is sufficiently close to optimal on the
original frame to exclude any new parent or tag dependency. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical LowerUnits Private
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C}
  (F : Frame U n (tolerance T m)) {α : Type} [HeightSource U α] (w : Name U → α) {q : Space n}

theorem displacement (i : Name U) {u : ℝ} (hu : |u| ≤ 1) :
    ‖(F.moving w).node u i - F.display i‖ ≤ 4 * ρ T m := by
  change ‖F.display i + offset w i • F.e +
    (slope i * u) • F.e - F.display i‖ ≤ _
  rw [add_assoc, add_sub_cancel_left]
  apply (norm_add_le ..).trans
  have hh := offset_bounds w i
  rw [norm_smul, norm_smul, F.unit, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.1]
  linarith [tilt i hu, (rho_bounds U).1]

theorem active_best (hC : 10000000 ^ 2 ≤ C) (hq : ‖q‖ = 1) {i : Name U}
    (hi : (F.moving w).Active (order U) q i) :
    F.ApproxBest (-q) i.val (8 * ρ T m) := by
  obtain ⟨u,hu,hw⟩ := (F.moving w).witness hi
  have err (j : Name U) : |⟪q,(F.moving w).node u j⟫ - ⟪q,F.point j.val⟫| ≤ 4 * ρ T m := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans (by rw [hq, one_mul]; exact F.displacement w j hu)
  have he := (F.moving w).winner_point hw
  refine ⟨i.property, by simpa using hq, ?_, ?_, by linarith [(rho_bounds U).1],
    tolerance_margin U hC⟩
  · have hm := (F.moving w).pick_base (order U) q u
    rw [he, Ellipsoid.score (F.moving w).unit (norm_ne_zero_iff.mp
      (by rw [hq]; norm_num))] at hm
    have h₀ : ⟪q,(F.moving w).node u i⟫ ≤ 0 := hm.trans (neg_nonpos.mpr (norm_nonneg _))
    have h := (abs_real_inner_le_norm q _).trans
      (by rw [hq, one_mul]; exact F.near i.property :
        ‖q‖ * ‖F.point i.val - (12 : ℝ) • F.e‖ ≤ 5)
    rw [inner_sub_right, real_inner_smul_right] at h
    rw [inner_neg_left]
    rcases lt_abs.mp (F.axial w hq hi) with hp | hp
    · linarith only [hp, h₀, (abs_le.mp h).1, (abs_le.mp (err i)).1, (rho_bounds U).2]
    exact hp
  · intro y hy
    let j : Name U := ⟨y,hy⟩
    have hm := (F.moving w).pick_node (is := order U) (i := j) (by simp [order]) q u
    rw [he] at hm
    rw [inner_neg_left, inner_neg_left]
    change -⟪q,F.point j.val⟫ ≤ _
    linarith only [hm, (abs_le.mp (err i)).1, (abs_le.mp (err j)).2]

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
end
