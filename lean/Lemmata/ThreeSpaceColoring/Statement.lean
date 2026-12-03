module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Unit-distance colorings of Euclidean three-space -/

@[expose] public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Every pair at Euclidean distance one receives different labels. -/
def Proper {X C : Type*} [PseudoMetricSpace X] (color : X → C) : Prop :=
  ∀ x y, dist x y = 1 → color x ≠ color y

/-- Each color class is measurable for the completion of Lebesgue volume. -/
def LebesgueColoring {k : ℕ} (color : Space → Fin k) : Prop :=
  ∀ i, NullMeasurableSet {x | color x = i} volume

/-- The measurable unit-distance chromatic number of three-space is at least eight. -/
def MeasurableLowerBound : Prop :=
  ¬ ∃ color : Space → Fin 7, LebesgueColoring color ∧ Proper color

/-- The ordinary unit-distance chromatic number of three-space is at least eight. -/
def OrdinaryLowerBound : Prop :=
  ¬ ∃ color : Space → Fin 7, Proper color

end Lemmata.ThreeSpaceColoring
