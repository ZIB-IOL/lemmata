module

public import Lemmata.ThreeSpaceColoring.SphereBoundary

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory

/-- All five classes in an almost-everywhere proper five-class spherical
partition have positive surface measure. -/
theorem five_spherical_classes_positive (C : SpherePalette 5) (i : Fin 5) : 0 < surface (C.carrier i) := by
  apply pos_iff_ne_zero.mpr
  intro hi
  apply sphere_four_impossible
  exact ⟨{
    carrier := fun j => C.carrier (i.succAbove j)
    measurable := fun j => C.measurable _
    independent := fun j => C.independent _
    disjoint := fun _ _ h => C.disjoint (Fin.succAbove_right_injective.ne h)
    cover := by
      filter_upwards [C.cover,measure_eq_zero_iff_ae_notMem.mp hi] with u hu hn
      obtain ⟨j,hj⟩ := hu
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun h => hn (h ▸ hj))
      exact ⟨l,hj⟩ }⟩

end Lemmata.ThreeSpaceNine
