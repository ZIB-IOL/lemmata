module

public import Lemmata.ThreeSpaceNine.ExceptionalShells
public import Lemmata.ThreeSpaceNine.SurfaceCaps

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory
open scoped ENNReal Topology

/-- The area of the shell of unit neighbors is linear in the exceptional
radius, since spherical cap area is exactly quadratic in chord radius. -/
theorem sphere_unitShell_area {a : UnitSphere × ℝ} (hr : 0 < a.2) (hs : a.2 < 1/2) :
    surface.real (unitShell a) = 2*a.2 := by
  rw [unitShell,measureReal_sdiff (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall
    (measure_ne_top _ _),measureReal_def,measureReal_def,surface_closedBall _ (by linarith) (by linarith),
    surface_closedBall _ (by linarith) (by linarith),ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Almost every sphere point eventually has no unit neighbor in a family
of exceptional caps whose total radii are summable over the scales. -/
theorem ae_sphere_avoids_exceptional_neighbors (B : ℕ → Finset (UnitSphere × ℝ))
    (hr : ∀ n, ∀ a ∈ B n, 0 < a.2 ∧ a.2 < 1/2)
    (hs : Summable (fun n => ∑ a ∈ B n, a.2)) :
    ∀ᵐ z ∂surface, ∀ᶠ n in atTop, ∀ a ∈ B n, ∀ y ∈ closedBall a.1 a.2, dist y z ≠ 1 := by
  let E (n) := ⋃ a ∈ B n, unitShell a
  have H (n) : surface (E n) ≤ ENNReal.ofReal (2 * ∑ a ∈ B n, a.2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top surface (E n))]
    apply ENNReal.ofReal_le_ofReal
    change surface.real (E n) ≤ _
    rw [Finset.mul_sum]
    exact (measureReal_biUnion_finset_le (μ := surface) (B n) unitShell).trans (Finset.sum_le_sum
      fun a ha => (sphere_unitShell_area (hr n a ha).1 (hr n a ha).2).le)
  have he := ae_eventually_notMem (ne_top_of_le_ne_top (hs.mul_left 2).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum H))
  filter_upwards [he] with z hz
  filter_upwards [hz] with n hn
  intro a ha y hy hd
  exact hn (mem_iUnion₂.mpr ⟨a,ha,mem_unitShell_of_dist_one (hr n a ha).1 hy hd⟩)

end Lemmata.ThreeSpaceNine
