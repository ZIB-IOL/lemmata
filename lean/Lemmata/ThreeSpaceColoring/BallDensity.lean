module

public import Lemmata.ThreeSpaceColoring.Statement
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

/-! # Local color densities in three-space -/

public section

namespace Lemmata.ThreeSpaceColoring

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

/-- Proportion of a closed ball occupied by a color class. Its boundary has
zero three-dimensional volume, so it also gives the open-ball average. -/
@[expose] noncomputable def ballDensity (A : Set Space) (r : ℝ) (x : Space) : ℝ :=
  volume.real (A ∩ closedBall x r) / volume.real (closedBall x r)

/-- Almost every point of the class has density one along shrinking balls. -/
theorem ae_ballDensity_tendsto_one (A : Set Space) :
    ∀ᵐ x ∂volume.restrict A, Tendsto (fun r => ballDensity A r x) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume A 1]
    with x hx
  have h := hx (fun _ : ℝ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (le_of_lt (show 0 < r from hr))))
  simpa only [Function.comp_def, ballDensity, measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, id_eq] using
    (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h

theorem density_translate (A : Set Space) (r : ℝ) (x : Space) :
    ballDensity A r x =
      volume.real (((x + ·) ⁻¹' A) ∩ closedBall 0 r) / volume.real (closedBall (0 : Space) r) := by
  have he : (x + ·) ⁻¹' closedBall x r = closedBall 0 r := by
    ext v
    simp [Metric.mem_closedBall, dist_eq_norm]
  unfold ballDensity
  simp only [measureReal_def]
  rw [← measure_preimage_add volume x (A ∩ closedBall x r),
      ← measure_preimage_add volume x (closedBall x r), preimage_inter, he]

/-- Translating both ends of a unit edge by the same vector gives a pointwise
bound at every pair of centers. -/
theorem ballDensity_add_le_one {A : Set Space} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {r : ℝ} (hr : 0 < r)
    {x y : Space} (hxy : dist x y = 1) :
    ballDensity A r x + ballDensity A r y ≤ 1 := by
  let B := closedBall (0 : Space) r
  let S (z : Space) := ((z + ·) ⁻¹' A) ∩ B
  have hm (z : Space) : MeasurableSet (S z) :=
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

end Lemmata.ThreeSpaceColoring
