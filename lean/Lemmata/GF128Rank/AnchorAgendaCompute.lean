module

public import Lemmata.GF128Rank.Rank13StarCompute
public import Lemmata.GF128Rank.PackedCodesCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The order on the four words is the one used by the edge search. -/
def Rank13Anchor.vertexWords (a : Rank13Anchor) : List (BitVec 7) :=
  [a.x0, a.x1, a.x2, a.x3]

def checkAnchorCommon (plane : List (BitVec 7)) (common : BitVec 7) : Bool :=
  plane.all fun x => paritySeven (common &&& invWord x)

/-- A shard covers all common covectors eligible on the representative. -/
def checkAnchorAgenda (p q : BitVec 7) (agenda : List Rank13Anchor) : Bool :=
  let plane : List (BitVec 7) := [1, p, q, 1 ^^^ p ^^^ q]
  allFieldWords.all fun common =>
    !checkAnchorCommon plane common || agenda.any (fun a =>
      a.common == common && sortMasks a.vertexWords == sortMasks plane)

end Lemmata.GF128Rank
