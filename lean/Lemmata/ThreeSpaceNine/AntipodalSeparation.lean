module

public import Lemmata.ThreeSpaceNine.PairTransport
public import Lemmata.ThreeSpaceNine.CycleGraphs

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

/-- At a persistent square the two essential diagonal supports are separated
even after taking the antipode of one of them. -/
theorem SquareTraces.antipodal_separation {C V} (D : SquareTraces C V)
    (hcy : HasLabeledCycle C (rotate V northPole) false) :
    ∃ δ > 0, Disjoint (cthickening δ (D.stateSupport 0))
      (cthickening δ ((fun t : AngularCircle => t+(π:AngularCircle)) ⁻¹' D.stateSupport 1)) := by
  have hd : Disjoint (D.stateSupport 0) ((fun t : AngularCircle => t+(π:AngularCircle)) ⁻¹' D.stateSupport 1) := by
    apply disjoint_left.mpr
    intro t ht hs
    have H := D.commonNeighbor_support ht hs
    rw [commonNeighbor_antipodal] at H
    exact hcy.outside (by decide : (4:Fin 5) ∉ cycleLabels false) H
  exact hd.exists_cthickenings Measure.isClosed_support.isCompact
    (Measure.isClosed_support.preimage (continuous_id.add continuous_const))

end Lemmata.ThreeSpaceNine
