module

public import Lemmata.ThreeSpaceColoring.Main

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring

/-- Every measurable proper coloring of three-space needs at least nine labels. -/
def MeasurableNine : Prop :=
  ¬ ∃ c : Space → Fin 8, LebesgueColoring c ∧ Proper c

/-- The unit-distance graph of three-space has chromatic number at least nine. -/
def OrdinaryNine : Prop := 9 ≤ unitDistanceGraph.chromaticNumber

end Lemmata.ThreeSpaceNine
