module

public import Lemmata.ThreeSpaceColoring.SphereBoundary
public import Lemmata.ThreeSpaceColoring.Fifteen
public import Lemmata.ThreeSpaceColoring.LocalEstimate
public import Lemmata.ThreeSpaceColoring.Ordinary
public import Lemmata.ThreeSpaceColoring.SphericalCompletion
public import Lemmata.ThreeSpaceColoring.NeighborAngle
public import Lemmata.ThreeSpaceColoring.PlanarCover
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

public section

namespace Lemmata.ThreeSpaceColoring

/-- The angular criterion for the measurable sphere theorem at radius one. -/
theorem sphere_angle_criterion :
    Real.cos neighborAngle = 1 / 3 ∧ Irrational (neighborAngle / Real.pi) :=
  ⟨cos_neighborAngle, irrational_neighborAngle_div_pi⟩

/-- Four independent Borel sets covering almost the whole unit sphere are the only
obstruction to a uniform three-class mass bound. -/
theorem spherical_compactness (h : ¬ Nonempty (SpherePalette 4)) : UniformSphereExclusion := by
  by_contra hf
  obtain ⟨c,hm,hc⟩ := exists_weak_four hf
  exact h (cores_of_weak_sphere c hm hc)

/-- A uniform positive lower bound for each triple of spherical color classes
would rule out a measurable seven-coloring of three-space. -/
theorem measurable_reduction (h : UniformSphereExclusion) : MeasurableLowerBound :=
  measurableLowerBound_of_uniformSphereExclusion h

/-- The unit-distance graph on Euclidean three-space. -/
def unitDistanceGraph : SimpleGraph Space where
  Adj x y := dist x y = 1
  symm := ⟨fun x y h => (dist_comm y x).trans h⟩
  loopless := ⟨fun x => by simp⟩

theorem unitDistanceGraph_colorable_iff {k : ℕ} :
    unitDistanceGraph.Colorable k ↔ ∃ c : Space → Fin k, Proper c := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c, fun _ _ h => c.valid h⟩
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c (fun {x y} h => hc x y h)⟩

-- DOCS_BEGIN_MAIN
/-- Each triple of spherical color classes has a uniform positive lower bound
on its total mass in any seven-color palette. -/
theorem uniform_sphere_exclusion : UniformSphereExclusion :=
  spherical_compactness sphere_four_impossible

/-- In every measurable seven-coloring whose random unit chords are proper
almost surely, any three distinct labels occupy uniformly positive total area. -/
theorem uniform_weak_sphere_exclusion :
    ∃ η : ℝ, 0 < η ∧ ∀ c : UnitSphere → Fin 7, AEMeasurable c surface →
      WeakSphereColoring c → ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
        η ≤ surface.real (c ⁻¹' {i}) + surface.real (c ⁻¹' {j}) + surface.real (c ⁻¹' {l}) :=
  weak_triple_exclusion_of_uniform uniform_sphere_exclusion

/-- Euclidean three-space admits no Lebesgue-measurable proper seven-coloring. -/
theorem measurable_eight : MeasurableLowerBound :=
  measurable_reduction uniform_sphere_exclusion

/-- Seven colors are insufficient even when the color classes are arbitrary. -/
theorem ordinary_eight : OrdinaryLowerBound := by
  rintro ⟨c,hc⟩
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  exact no_seven_cores_of_estimates uniform_sphere_exclusion spherical_translation_estimate C

/-- The ordinary unit-distance chromatic number of three-space lies between
eight and fifteen, inclusive. -/
theorem ordinary_bounds :
    8 ≤ unitDistanceGraph.chromaticNumber ∧ unitDistanceGraph.chromaticNumber ≤ 15 := by
  constructor
  · change (7 : ℕ∞) + 1 ≤ _
    apply (ENat.add_one_le_iff (ENat.natCast_ne_top 7)).2
    exact lt_of_not_ge fun h => ordinary_eight
      (unitDistanceGraph_colorable_iff.mp (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))
  · exact (unitDistanceGraph_colorable_iff.mpr ordinary_fifteen).chromaticNumber_le
-- DOCS_END_MAIN

end Lemmata.ThreeSpaceColoring
