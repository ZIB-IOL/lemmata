module

public import Lemmata.ThreeSpaceNine.ChartSupport
public import Lemmata.ThreeSpaceNine.CapFractions

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set Real
open scoped RealInnerProductSpace

/-- Stereographic radius of the chord cap of radius r centered at the chart origin. -/
noncomputable def planarRadius (r : ℝ) : ℝ := r / sqrt (4-r^2)

theorem planarRadius_pos {r : ℝ} (hr : 0 < r) (hr' : r < 2) : 0 < planarRadius r :=
  div_pos hr (sqrt_pos.mpr (by nlinarith [(sq_lt_sq₀ hr.le (by norm_num : (0:ℝ) ≤ 2)).mpr hr']))

theorem chartPlane_sphere (V : FrameGroup) (z : ℂ) : chartPlane V (chartSphere V z) = z := by
  unfold chartPlane chartSphere
  rw [← rotate_mul,inv_mul_cancel]
  exact toPlane_fromPlane z

private theorem pole_origin_dist (V : FrameGroup) : dist (rotate V northPole) (chartSphere V 0) = 2 := by
  rw [chartSphere,dist_rotate]
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [sphere_dist_sq,inner_north]
  change 2-2*(1-2/stereoWeight 0) = 2^2
  norm_num [stereoWeight]

theorem cap_avoids_pole {V : FrameGroup} {r : ℝ} (hr : r < 2) {u : UnitSphere}
    (hu : u ∈ closedBall (chartSphere V 0) r) : u ≠ rotate V northPole := by
  intro he
  have H := mem_closedBall.mp hu
  rw [he,pole_origin_dist] at H
  exact hr.not_ge H

private theorem cap_radius_comparisons (V : FrameGroup) (z : ℂ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    (dist (chartSphere V z) (chartSphere V 0) ≤ r ↔ ‖z‖ ≤ planarRadius r) ∧
    (dist (chartSphere V z) (chartSphere V 0) = r ↔ ‖z‖ = planarRadius r) := by
  have he := fromPlane_dist_sq z 0
  rw [dist_zero_right] at he
  simp only [stereoWeight,← Complex.sq_norm,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] at he
  have hD : 0 < 4-r^2 := by nlinarith [(sq_lt_sq₀ hr.le (by norm_num : (0:ℝ) ≤ 2)).mpr hr']
  have hs : (planarRadius r)^2 = r^2/(4-r^2) := by rw [planarRadius,div_pow,sq_sqrt hD.le]
  have hpos : 0 < 1+‖z‖^2 := by positivity
  simp only [chartSphere,dist_rotate]
  rw [← sq_le_sq₀ dist_nonneg hr.le,← sq_le_sq₀ (norm_nonneg _) (planarRadius_pos hr hr').le,
    ← sq_eq_sq₀ dist_nonneg hr.le,← sq_eq_sq₀ (norm_nonneg _) (planarRadius_pos hr hr').le,
    hs,le_div_iff₀ hD,eq_div_iff hD.ne']
  let d := dist (fromPlane z) (fromPlane 0)
  change (d^2 ≤ r^2 ↔ _) ∧ (d^2 = r^2 ↔ _)
  change d^2 * (1+‖z‖^2) = 4*‖z‖^2 at he
  rw [← mul_le_mul_iff_left₀ hpos,← mul_left_inj' hpos.ne']
  constructor <;> constructor <;> intro H <;> nlinarith only [H,he]

/-- The same chart identifies every closed concentric cap and its boundary
with a closed disk and its boundary. -/
theorem chartSphere_cap (V : FrameGroup) {r : ℝ} (hr : 0 < r) (hr' : r < 2) (z : ℂ) :
    (chartSphere V z ∈ closedBall (chartSphere V 0) r ↔ z ∈ closedBall 0 (planarRadius r)) ∧
    (chartSphere V z ∈ sphere (chartSphere V 0) r ↔ z ∈ sphere 0 (planarRadius r)) := by
  simpa only [mem_closedBall,mem_sphere,dist_zero_right] using cap_radius_comparisons V z hr hr'

/-- Center stereographic coordinates at a specified sphere point. -/
theorem exists_centered_chart (x : UnitSphere) : ∃ V, chartSphere V 0 = x := by
  obtain ⟨V,hV,_⟩ := exists_small_frame (fromPlane 0) x
  exact ⟨V,hV⟩

end Lemmata.ThreeSpaceNine
