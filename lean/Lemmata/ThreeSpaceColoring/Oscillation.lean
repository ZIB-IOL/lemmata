module

public import Lemmata.ThreeSpaceColoring.BallDensity

/-! # Oscillation of ball densities

Translation by distance $d$ adds at most the annulus between radii $r$ and
$r+d$. Its relative volume is bounded by $7d/r$ when $d$ is at most $r$.
-/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set

private theorem closedBall_volume (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 3 * volume.real (closedBall (0 : Space) 1) := by
  simpa [Space] using Measure.addHaar_real_closedBall' volume x hr

theorem ballDensity_nonneg (A : Set Space) (r : ℝ) (x : Space) : 0 ≤ ballDensity A r x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem ballDensity_le_one (A : Set Space) {r : ℝ} (hr : 0 < r) (x : Space) :
    ballDensity A r x ≤ 1 := by
  apply (div_le_one (ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne)).mpr
  exact measureReal_mono inter_subset_right measure_closedBall_lt_top.ne

private theorem ballDensity_sub_le (A : Set Space) {r : ℝ} (hr : 0 < r) (x y : Space) :
    ballDensity A r x - ballDensity A r y ≤ (7 / r) * dist x y := by
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  by_cases hdr : d ≤ r
  · let U := closedBall y (r + d)
    let B := closedBall y r
    have hu : closedBall x r ⊆ U := by
      intro z hz
      exact (dist_triangle z x y).trans (add_le_add_left hz _)
    have hsub : A ∩ closedBall x r ⊆ (A ∩ B) ∪ (U \ B) := by
      intro z hz
      by_cases h : z ∈ B
      · exact Or.inl ⟨hz.1, h⟩
      · exact Or.inr ⟨hu hz.2, h⟩
    have hU : volume U ≠ ⊤ := measure_closedBall_lt_top.ne
    have hB : B ⊆ U := closedBall_subset_closedBall (by linarith)
    have hfin := measure_ne_top_of_subset
      (union_subset (inter_subset_right.trans hB) sdiff_subset : (A ∩ B) ∪ (U \ B) ⊆ U) hU
    have hm := (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
    rw [measureReal_sdiff hB measurableSet_closedBall hU] at hm
    let V := volume.real (closedBall (0 : Space) 1)
    have hV : 0 < V := ENNReal.toReal_pos
      (measure_closedBall_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne' measure_closedBall_lt_top.ne
    have hbound : (r+d)^3 - r^3 ≤ 7 * d * r^2 := by
      have h₁ := mul_nonneg (sub_nonneg.mpr hdr) (mul_nonneg hd hr.le)
      have h₂ := mul_nonneg (sub_nonneg.mpr hdr) (sq_nonneg d)
      nlinarith
    change volume.real (A ∩ closedBall x r) ≤ volume.real (A ∩ closedBall y r) +
      (volume.real (closedBall y (r+d)) - volume.real (closedBall y r)) at hm
    rw [closedBall_volume y (add_nonneg hr.le hd), closedBall_volume y hr.le] at hm
    simp only [ballDensity, closedBall_volume _ hr.le]
    change _ / (r^3 * V) - _ / (r^3 * V) ≤ 7 / r * d
    rw [← sub_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ((r+d)^3 - r^3) * V := by dsimp [V]; linarith
      _ ≤ (7*d*r^2) * V := mul_le_mul_of_nonneg_right hbound hV.le
      _ = _ := by field_simp
  · have h₁ := ballDensity_le_one A hr x
    have h₂ := ballDensity_nonneg A r y
    have h₃ : 1 ≤ (7 / r) * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    linarith

/-- Uniform Lipschitz bound in three dimensions. -/
theorem ballDensity_dist_le (A : Set Space) {r : ℝ} (hr : 0 < r) (x y : Space) :
    dist (ballDensity A r x) (ballDensity A r y) ≤ (7 / r) * dist x y := by
  rw [Real.dist_eq, abs_le]
  have h := ballDensity_sub_le A hr y x
  rw [dist_comm y x] at h
  exact ⟨by linarith, ballDensity_sub_le A hr x y⟩

theorem continuous_ballDensity (A : Set Space) {r : ℝ} (hr : 0 < r) :
    Continuous (ballDensity A r) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨7 / r, by positivity⟩) (ballDensity_dist_le A hr)).continuous

end Lemmata.ThreeSpaceColoring
