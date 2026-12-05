module

public import Lemmata.ThreeSpaceColoring.Oscillation
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory
open scoped ENNReal Topology

/-- A shell containing every unit-distance neighbor of points of a small ball. -/
@[expose] def unitShell {X : Type*} [PseudoMetricSpace X] (a : X × ℝ) : Set X :=
  closedBall a.1 (1+2*a.2) \ closedBall a.1 (1-2*a.2)

theorem mem_unitShell_of_dist_one {X : Type*} [PseudoMetricSpace X] {a : X × ℝ} (hr : 0 < a.2) {y z : X}
    (hy : y ∈ closedBall a.1 a.2) (hz : dist y z = 1) : z ∈ unitShell a := by
  have h₁ := dist_triangle z y a.1
  have h₂ := dist_triangle_right y z a.1
  rw [dist_comm z y, hz] at h₁
  rw [hz] at h₂
  change dist y a.1 ≤ a.2 at hy
  exact ⟨show dist z a.1 ≤ 1+2*a.2 by linarith, show ¬dist z a.1 ≤ 1-2*a.2 by linarith⟩

private theorem unitShell_volume_le {a : Space × ℝ} (hr : 0 < a.2) (hsmall : a.2 ≤ 1/2) :
    volume.real (unitShell a) ≤ 16 * volume.real (closedBall (0 : Space) 1) * a.2 := by
  have vol (r : ℝ) (h : 0 ≤ r) : volume.real (closedBall a.1 r) =
      r^3 * volume.real (closedBall (0 : Space) 1) := by
    simpa [Space] using Measure.addHaar_real_closedBall' volume a.1 h
  rw [unitShell, measureReal_sdiff (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall
    measure_closedBall_lt_top.ne, vol _ (by linarith), vol _ (by linarith)]
  have he : a.2^3 ≤ a.2/4 := by
    have hu := (sq_le_sq₀ hr.le (by norm_num : (0:ℝ) ≤ 1/2)).mpr hsmall
    nlinarith [mul_le_mul_of_nonneg_right hu hr.le]
  have hv : 0 ≤ volume.real (closedBall (0 : Space) 1) := measureReal_nonneg
  have h := mul_le_mul_of_nonneg_right (show (1+2*a.2)^3 - (1-2*a.2)^3 ≤ 16*a.2 by nlinarith) hv
  linarith only [h, sub_mul ((1+2*a.2)^3) ((1-2*a.2)^3) (volume.real (closedBall (0 : Space) 1)),
    mul_right_comm (16:ℝ) a.2 (volume.real (closedBall (0 : Space) 1))]

/-- If the sums of exceptional radii over the scales are summable, almost every
point has no unit neighbor in any exceptional ball at all sufficiently late scales. -/
theorem ae_eventually_avoids_exceptional_neighbors (B : ℕ → Finset (Space × ℝ))
    (hr : ∀ n, ∀ a ∈ B n, 0 < a.2 ∧ a.2 ≤ 1/2)
    (hs : Summable (fun n => ∑ a ∈ B n, a.2)) :
    ∀ᵐ z ∂volume, ∀ᶠ n in atTop, ∀ a ∈ B n, ∀ y ∈ closedBall a.1 a.2, dist y z ≠ 1 := by
  let V := 16 * volume.real (closedBall (0 : Space) 1)
  let E (n) := ⋃ a ∈ B n, unitShell a
  have ht (n) : volume (E n) ≠ ⊤ := by
    apply measure_biUnion_ne_top (B n).finite_toSet
    exact fun a _ => measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hsum (n) : volume (E n) ≤ ENNReal.ofReal (V * ∑ a ∈ B n, a.2) := by
    rw [← ENNReal.ofReal_toReal (ht n)]
    apply ENNReal.ofReal_le_ofReal
    change volume.real (E n) ≤ _
    rw [Finset.mul_sum]
    exact (measureReal_biUnion_finset_le (μ := volume) (B n) unitShell).trans
      (Finset.sum_le_sum (fun a ha => unitShell_volume_le (hr n a ha).1 (hr n a ha).2))
  have hav := ae_eventually_notMem (ne_top_of_le_ne_top (hs.mul_left V).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum hsum))
  filter_upwards [hav] with z hz
  filter_upwards [hz] with n hn
  intro a ha y hy he
  exact hn (mem_iUnion₂.mpr ⟨a, ha, mem_unitShell_of_dist_one (hr n a ha).1 hy he⟩)

end Lemmata.ThreeSpaceNine
