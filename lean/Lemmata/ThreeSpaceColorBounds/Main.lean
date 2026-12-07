module

public import Lemmata.ThreeSpaceNine.Main
public import Lemmata.ThreeSpaceColorBounds.Tilings
public import Lemmata.ThreeSpaceColorBounds.OrdinaryShell
public import Lemmata.ThreeSpaceColorBounds.SlabBound
public import Lemmata.ThreeSpaceColorBounds.Approximation
public import Lemmata.ThreeSpaceColorBounds.Grid
public import Lemmata.ThreeSpaceColorBounds.Clique
public import Lemmata.ThreeSpaceColorBounds.ChromaticNumbers
public import Lemmata.ThreeSpaceColorBounds.NineObstructions
public import Lemmata.ThreeSpaceColorBounds.Spheres.Consequences
public import Lemmata.ThreeSpaceColorBounds.Spheres.Iteration
public import Lemmata.ThreeSpaceColorBounds.Spheres.Transfer

/-! # The spatial and spherical unit-distance chromatic numbers -/

public section

namespace Lemmata.ThreeSpaceColorBounds

open Lemmata.ThreeSpaceColoring SphereReduction
open scoped ENNReal Classical

-- DOCS_BEGIN_MAIN
/-- The ordinary chromatic number of Euclidean three-space is at least three
more than the surface-measurable chromatic number of its unit sphere. -/
theorem sphere_plus_three_le_space :
    ((sphericalChromaticNumber + 3 : ℕ) : ℕ∞) ≤ unitDistanceGraph.chromaticNumber := by
  have hl := sphericalChromaticNumber_bounds.1
  let m := sphericalChromaticNumber-1
  have : NeZero m := ⟨by dsimp [m]; omega⟩
  have H : ¬ SphereColorable m := fun h => by
    have := sphericalChromaticNumber_le_iff.mpr h
    dsimp [m] at this
    omega
  have eq : sphericalChromaticNumber+3=m+4 := by dsimp [m]; omega
  rw [eq]
  exact Persistence.space_lower_of_sphere_lower H
-- DOCS_END_MAIN

end Lemmata.ThreeSpaceColorBounds
