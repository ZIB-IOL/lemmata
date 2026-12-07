module

public import Lemmata.GF128Rank.AnchorAgendaDataCompute
public import Lemmata.GF128Rank.ProjectedRank13Compute
public import Lemmata.GF128Rank.ProjectedRank14Compute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks

inductive PlaneShape
  | thirteen
  | three
  | five
  deriving BEq, ReflBEq, LawfulBEq

abbrev PlaneTask := PlaneShape × Nat

def PlaneTask.check (task : PlaneTask) : Bool :=
  match anchorRecords[task.2]? with
  | none => false
  | some ((b,c), rows) =>
    match task.1 with
    | .thirteen => rows.all checkRank13ProjectedAnchor
    | .three => typeThreeProjectedPlane [1,b,c,1 ^^^ b ^^^ c]
    | .five => typeFiveProjectedPlane [1,b,c,1 ^^^ b ^^^ c]

end Lemmata.GF128Rank.ClosedChecks
