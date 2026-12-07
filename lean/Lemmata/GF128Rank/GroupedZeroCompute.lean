module

public import Lemmata.GF128Rank.GroupedSubsumsCompute
public import Lemmata.GF128Rank.KernelFormsCompute
public import Lemmata.GF128Rank.ProjectedAtomsCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The nonzero quotient tags of the rank-one words, recognized in the fast
census. -/
def fastGroupedTargets (relaxed field : List (BitVec 49)) : List (BitVec 49) :=
  let reducer := buildEchelon relaxed
  let tags := spanWords field
  (rankOneCensusFast relaxed (addPackedSlices relaxed)).flatMap fun w =>
    tags.filterMap fun v =>
      let candidate := w ^^^ v
      if reduceEchelon reducer candidate == 0 then some candidate else none

/-- A box describes allowed atom splits for each group. Its relaxation spans
all atoms occurring in any allowed split. -/
abbrev SplitBox := List (List (List (BitVec 49)))

def splitBoxRelaxation (groups : SplitBox) : List (BitVec 49) :=
  groups.flatten.flatten.eraseDups

def splitBoxWords (groups : SplitBox) : List (BitVec 49) :=
  xorChoices (groups.map (fun xs => (xs.flatMap spanWords).eraseDups))

/-- Exact outside rank-one census in a relaxation, followed by the two lists
of subsums. The dimension test prevents a larger slice intersection. -/
def checkZeroBox (groups : SplitBox) (field : List (BitVec 7)) : Bool :=
  let relaxed := splitBoxRelaxation groups
  let larger := addPackedSlices relaxed
  let extra := field.map sliceWord
  (buildEchelon larger).length == (buildEchelon relaxed).length + 4 &&
    checkSamePackedSpan larger (relaxed ++ extra) &&
    noGroupedSumHit (fastGroupedTargets relaxed extra) (splitBoxWords (groups.take 3))
      (splitBoxWords (groups.drop 3))

def projectedGroupedTargets (relaxed field : List (BitVec 49)) (table : AtomProjectionTable) :
    List (BitVec 49) :=
  let reducer := buildEchelon relaxed
  let tags := spanWords field
  (rankOneCensusProjected relaxed table).flatMap fun w =>
    tags.filterMap fun v =>
      let candidate := w ^^^ v
      if reduceEchelon reducer candidate == 0 then some candidate else none

/-- The same zero-fibre test with a certified projection table for the
matrix units. -/
def checkZeroBoxProjected (groups : SplitBox) (field : List (BitVec 7))
    (table : AtomProjectionTable) : Bool :=
  let relaxed := splitBoxRelaxation groups
  let larger := addPackedSlices relaxed
  let extra := field.map sliceWord
  (buildEchelon larger).length == (buildEchelon relaxed).length + 4 &&
    checkSamePackedSpan larger (relaxed ++ extra) &&
    checkAtomProjectionTable (buildEchelon larger) table &&
    noGroupedSumHit (projectedGroupedTargets relaxed extra table) (splitBoxWords (groups.take 3))
      (splitBoxWords (groups.drop 3))

end Lemmata.GF128Rank
