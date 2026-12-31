module

public import Lemmata.RollingBallRegret.Unknown.MovingFrame
public import Mathlib.Tactic

/-! No change in the comparator is needed. The unshifted nodes lie
between their raised means and the central transverse disk. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical LowerUnits Node Private
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}
  (F : Frame U n η) {α : Type} [HeightSource U α] (w : Name U → α) (g : Guess (slots T m))

theorem transverse_mem {z : Space n} (hz : ‖z‖ ≤ 24) (he : ⟪F.e,z⟫ = 0) :
    z ∈ ((F.moving w).support (nodup U)).core := by
  have hn : ‖(24 : ℝ)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 24⁻¹)]
    linarith
  have h := (F.moving w).solid (nodup U) hn
  change Ellipsoid.stretch F.e _ ∈ _ at h
  simpa [Ellipsoid.stretch, real_inner_smul_right, he, smul_inv_smul₀] using h

theorem old_mem (i : Name U) : F.display i ∈ ((F.moving w).support (nodup U)).core := by
  let M := (F.moving w).support (nodup U)
  let x := F.display i
  let b := ⟪F.e,x⟫
  have hb : 0 ≤ b := by
    unfold b x display
    rw [F.vertical]
    linarith [height_le i.property]
  have hperp : ⟪F.e,x - b • F.e⟫ = 0 := by
    simp [b, inner_sub_right, real_inner_smul_right, F.unit]
  have hnorm : ‖x - b • F.e‖ ≤ 24 := by
    have hs := norm_sub_sq_real x (b • F.e)
    rw [norm_smul, F.unit, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm F.e x] at hs
    have hx : ‖x‖ ≤ 17 := F.display_norm i
    change _ = ‖x‖ ^ 2 - 2 * (b * b) + b ^ 2 at hs
    nlinarith only [hs, pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg b,
      norm_nonneg (x - b • F.e)]
  apply M.mem.mpr
  intro q
  rcases le_total 0 ⟪q,F.e⟫ with h | h
  · have hh := M.mem.mp (F.transverse_mem w hnorm hperp) q
    rw [inner_sub_right, real_inner_smul_right] at hh
    exact hh.trans (sub_le_self _ (mul_nonneg hb h))
  have hh := M.mem.mp ((F.moving w).node_mem (nodup U) (i := i) (by simp [order])) q
  change _ ≤ ⟪q,x + offset w i • F.e⟫ at hh
  rw [inner_add_right, real_inner_smul_right] at hh
  exact hh.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (offset_bounds w i).1 h))

theorem moving_comparator : (F.movingGame w g).Comparator (F.benchmark g) := by
  have h := F.comparator g
  refine ⟨?_, h.height, h.tags, h.matches_signal⟩
  let M := (F.moving w).support (nodup U)
  refine ⟨_, M.convex.sum_mem
    (fun _ _ => show 0 ≤ mass T m by unfold mass; positivity)
    (mass_sum T m) (fun c _ => F.old_mem w ⟨first g c, first_legal U g c⟩),
    U.a • F.e, ?_, rfl⟩
  simp [Metric.mem_closedBall, norm_smul, F.unit, abs_of_pos U.pos]

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
end
