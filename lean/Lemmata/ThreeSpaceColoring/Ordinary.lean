module

public import Lemmata.ThreeSpaceColoring.ProductCoordinates
public import Lemmata.ThreeSpaceColoring.Transfer.HN3.Density

/-! # Transfer from an arbitrary coloring to Borel cores -/

public section

namespace Lemmata.ThreeSpaceColoring

/-- Bass's three-dimensional transfer produces a conull independent Borel
palette from an arbitrary proper coloring of the same size. -/
theorem cores_of_arbitrary_coloring {k : ℕ} [NeZero k] (c : Space → Fin k) (hc : Proper c) :
    Nonempty (ColorClasses k) := by
  let e := horizontalCoordinates
  have H (x y : ℂ × ℝ) (hd : Transfer.OAI.HN3.usq (x-y) = 1) : c (e.symm x) ≠ c (e.symm y) := by
    apply hc
    have hh := coordinate_distance_sq (e.symm x) (e.symm y)
    change dist (e.symm x) (e.symm y)^2 = ‖(e (e.symm x)).1-(e (e.symm y)).1‖^2 +
      ((e (e.symm x)).2-(e (e.symm y)).2)^2 at hh
    simp only [LinearEquiv.apply_symm_apply] at hh
    change ‖x.1-y.1‖^2 + (x.2-y.2)^2 = 1 at hd
    nlinarith [show 0 ≤ dist (e.symm x) (e.symm y) from dist_nonneg]
  obtain ⟨A,hm,hd,hcov,hi⟩ := Transfer.OAI.HN3.proper_partition3 (c ∘ e.symm) H
  exact cores_from_product A hm hd hcov hi

end Lemmata.ThreeSpaceColoring
