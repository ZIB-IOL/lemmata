module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Model
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Translation averages in arbitrary dimension, following ThreeSpaceColoring/BallDensity. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
variable {d : ℕ}
/-- Proportion of a closed ball occupied by a color class. Its boundary has
zero volume in positive dimension, so it also gives the open-ball average. -/
noncomputable def ballDensity (A : Set (E d)) (r : ℝ) (x : (E d)) : ℝ :=
  volume.real (A ∩ closedBall x r) / volume.real (closedBall x r)

/-- Almost every point of the class has density one along shrinking balls. -/
theorem ae_ballDensity_tendsto_one (A : Set (E d)) :
    ∀ᵐ x ∂volume.restrict A, Tendsto (fun r => ballDensity A r x) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume A 1]
    with x hx
  have h := hx (fun _ : ℝ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (le_of_lt (show 0 < r from hr))))
  simpa only [Function.comp_def, ballDensity, measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, id_eq] using
    (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h

theorem density_translate (A : Set (E d)) (r : ℝ) (x : (E d)) :
    ballDensity A r x =
      volume.real (((x + ·) ⁻¹' A) ∩ closedBall 0 r) / volume.real (closedBall (0 : (E d)) r) := by
  have he : (x + ·) ⁻¹' closedBall x r = closedBall 0 r := by
    ext v
    simp [Metric.mem_closedBall, dist_eq_norm]
  unfold ballDensity
  simp only [measureReal_def]
  rw [← measure_preimage_add volume x (A ∩ closedBall x r),
      ← measure_preimage_add volume x (closedBall x r), preimage_inter, he]

/-- Translating both ends of a unit edge by the same vector gives a pointwise
bound at every pair of centers. -/
theorem ballDensity_add_le_one {A : Set (E d)} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {r : ℝ} (hr : 0 < r)
    {x y : (E d)} (hxy : dist x y = 1) :
    ballDensity A r x + ballDensity A r y ≤ 1 := by
  let B := closedBall (0 : (E d)) r
  let S (z : (E d)) := ((z + ·) ⁻¹' A) ∩ B
  have hm (z : (E d)) : MeasurableSet (S z) :=
    (hA.preimage (measurable_const.add measurable_id)).inter measurableSet_closedBall
  have hdis : Disjoint (S x) (S y) := by
    refine disjoint_left.mpr fun v hv hw => hind _ hv.1 _ hw.1 ?_
    simpa using hxy
  have hB : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hreal : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 hr).ne' hB
  have hsub : S x ∪ S y ⊆ B := union_subset inter_subset_right inter_subset_right
  have hsum : volume.real (S x) + volume.real (S y) ≤ volume.real B := by
    rw [← measureReal_union hdis (hm y) (measure_ne_top_of_subset inter_subset_right hB)
      (measure_ne_top_of_subset inter_subset_right hB)]
    exact measureReal_mono hsub hB
  rw [density_translate A r x, density_translate A r y, ← add_div, div_le_one hreal]
  exact hsum


private theorem ball_volume (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ d * volume.real (closedBall (0 : E d) 1) := by
  simpa using Measure.addHaar_real_closedBall' volume x hr

private theorem density_sub_le (A : Set (E d)) {r : ℝ} (hr : 0 < r) (x y : E d) :
    ballDensity A r x - ballDensity A r y ≤ ((r+dist x y)^d - r^d) / r^d := by
  let t := dist x y
  have hd : 0 ≤ t := dist_nonneg
  let U := closedBall y (r + t)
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
  let V := volume.real (closedBall (0 : E d) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_closedBall_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne' measure_closedBall_lt_top.ne
  change volume.real (A ∩ closedBall x r) ≤ volume.real (A ∩ closedBall y r) +
    (volume.real (closedBall y (r+t)) - volume.real (closedBall y r)) at hm
  rw [ball_volume y (add_nonneg hr.le hd), ball_volume y hr.le] at hm
  simp only [ballDensity, ball_volume _ hr.le]
  change _ / (r^d * V) - _ / (r^d * V) ≤ ((r+t)^d - r^d) / r^d
  rw [← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have H : volume.real (A ∩ closedBall x r) - volume.real (A ∩ closedBall y r) ≤
      ((r+t)^d - r^d) * V := by dsimp [V]; linarith
  calc
    _ ≤ (((r+t)^d - r^d) * V) * r^d := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by ring

theorem continuous_ballDensity (A : Set (E d)) {r : ℝ} (hr : 0 < r) : Continuous (ballDensity A r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have H : Tendsto (fun y : E d => ((r+dist y x)^d - r^d) / r^d) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E d => ((r+dist y x)^d - r^d) / r^d) := by fun_prop
    simpa using (hc.continuousAt (x := x)).tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) H
  rw [Real.dist_eq, abs_le]
  have h := density_sub_le A hr x y
  rw [dist_comm x y] at h
  exact ⟨by linarith, density_sub_le A hr y x⟩

end Lemmata.ThreeSpaceColorBounds.Spheres
