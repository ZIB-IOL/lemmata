module

public import Lemmata.ThreeSpaceNine.Statement
public import Lemmata.ThreeSpaceNine.NonfaceSelection
public import Lemmata.ThreeSpaceNine.FiveGroups
public import Lemmata.ThreeSpaceNine.Finite.TrianglePeeling
public import Lemmata.ThreeSpaceNine.Finite.Pentagon
public import Lemmata.ThreeSpaceNine.SphereRainbow

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring

/-- Excluding eight independent Borel classes covering almost all of three-space
suffices for both the ordinary and the measurable lower bounds. -/
theorem nine_of_no_eight_cores (h : ¬ Nonempty (ColorClasses 8)) :
    MeasurableNine ∧ OrdinaryNine := by
  constructor
  · rintro ⟨c, hm, hp⟩
    exact h (colorClasses_of_coloring hm hp)
  · change (8 : ℕ∞) + 1 ≤ unitDistanceGraph.chromaticNumber
    apply (ENat.add_one_le_iff (ENat.natCast_ne_top 8)).2
    apply lt_of_not_ge
    intro hχ
    obtain ⟨c, hc⟩ := unitDistanceGraph_colorable_iff.mp
      (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
    exact h (cores_of_arbitrary_coloring c hc)

/-- Every eight-class spatial partition produces one of two measurable sphere obstructions. -/
theorem sphere_alternatives_of_eight (C : ColorClasses 8) :
    (∃ B : SpherePalette 5, NoRainbowCircle B.carrier) ∨ Finite.PentagonTarget := by
  obtain ⟨x, A, hc, hp⟩ := Finite.exists_persistent_triangle_core C
  exact Finite.triangle_core_reduction C x A hc hp

/-- Eight spatial classes force five independent spherical classes with
no plane circle meeting all five. -/
theorem sphere_without_rainbow_of_eight (C : ColorClasses 8) :
    ∃ B : SpherePalette 5, NoRainbowCircle B.carrier :=
  (sphere_alternatives_of_eight C).resolve_right Finite.pentagonTarget_impossible

/-- A rainbow-circle theorem for five spherical classes suffices for both
unit-distance chromatic lower bounds in three-space. -/
theorem nine_of_rainbow_circles (hr : ¬ ∃ B : SpherePalette 5, NoRainbowCircle B.carrier) :
    MeasurableNine ∧ OrdinaryNine :=
  nine_of_no_eight_cores (fun ⟨C⟩ => hr (sphere_without_rainbow_of_eight C))

-- DOCS_BEGIN_MAIN
/-- Both the measurable and the ordinary unit-distance chromatic numbers
of Euclidean three-space are at least nine. -/
theorem three_space_chromatic_lower_bounds :
    (¬ ∃ c : Space → Fin 8, LebesgueColoring c ∧ Proper c) ∧
    9 ≤ unitDistanceGraph.chromaticNumber := by
  apply nine_of_rainbow_circles
  rintro ⟨C, hC⟩
  obtain ⟨b, hb, U, t, ht⟩ := five_classes_rainbow_circle C
  exact hC b hb U t ht
-- DOCS_END_MAIN

end Lemmata.ThreeSpaceNine
