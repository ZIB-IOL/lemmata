module

public import Lemmata.ThreeSpaceNine.SquareTraceStates
public import Lemmata.ThreeSpaceNine.CycleGraphs

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal Topology

theorem squareEdge_mem : ∀ j, squareEdge j ∈ cycleEdges false := by decide +kernel

theorem exists_squareTraces {C : SpherePalette 5} {V : FrameGroup}
    (h : HasLabeledCycle C (rotate V northPole) false) : Nonempty (SquareTraces C V) := by
  classical
  have H (j : Fin 4) := (h _ _ (squareEdge_mem j)).2.avoidable V (C := C)
  choose A ha hz using H
  choose B hb using exists_oneSidedTrace C V
  exact ⟨⟨Sum.elim A B,by rintro (l|s); exact ha l; exact (hb s).isTrace,
    fun j => hz j,fun s => hb s⟩⟩

end Lemmata.ThreeSpaceNine
