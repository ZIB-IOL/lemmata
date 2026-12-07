module

public import Lemmata.ThreeSpaceColorBounds.Persistence

/-! # The ordinary spatial and measurable spherical chromatic numbers -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring SphereReduction MeasureTheory
open scoped ENNReal Classical

theorem sphereColorable_mono {a b : ℕ} (h : a ≤ b) (ha : SphereColorable a) : SphereColorable b := by
  obtain ⟨c,hc,hm⟩ := ha
  let e := Fin.castLEEmb h
  have H := (measurable_of_finite e).comp_aemeasurable (aemeasurable_to_countable' (f := c) hm)
  exact ⟨e ∘ c,fun x y hxy => e.injective.ne (hc x y hxy),fun i => H.nullMeasurable (measurableSet_singleton i)⟩

theorem no_four_measurable_sphere : ¬ SphereColorable 4 := by
  rintro ⟨c,hc,hm⟩
  have H : AEMeasurable c surface := aemeasurable_to_countable' hm
  have hw : WeakSphereColoring c := .of_forall fun U => hc _ _ (by rw [dist_rotate,dist_north_neighbor])
  exact sphere_four_impossible (cores_of_weak_sphere (H.mk c) H.measurable_mk (hw.congr H.ae_eq_mk))

theorem twelve_measurable_sphere : SphereColorable 12 := by
  obtain ⟨c,hc⟩ := ordinary_fifteen
  exact Persistence.sphere_of_space c hc

/-- Least number of colors in a proper coloring of the entire unit sphere whose
classes are measurable for the completion of surface measure. -/
noncomputable def sphericalChromaticNumber : ℕ := Nat.find (⟨12,twelve_measurable_sphere⟩ : ∃ m, SphereColorable m)

theorem sphericalChromaticNumber_le_iff {m : ℕ} : sphericalChromaticNumber ≤ m ↔ SphereColorable m :=
  ⟨fun h => sphereColorable_mono h (Nat.find_spec _),fun h => Nat.find_min' _ h⟩

theorem sphericalChromaticNumber_bounds : 5 ≤ sphericalChromaticNumber ∧ sphericalChromaticNumber ≤ 12 := by
  refine ⟨?_,sphericalChromaticNumber_le_iff.mpr twelve_measurable_sphere⟩
  by_contra! h
  exact no_four_measurable_sphere (sphericalChromaticNumber_le_iff.mp (by omega))

end Lemmata.ThreeSpaceColorBounds
