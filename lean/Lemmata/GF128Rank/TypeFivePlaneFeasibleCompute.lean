module

public import Lemmata.GF128Rank.TypeFiveLowerCompute

@[expose] public section

namespace Lemmata.GF128Rank

def typeFivePlaneVertex (b c : BitVec 7) (i : Fin 4) : BitVec 7 :=
  (typeFiveLowerPlaneWords b c)[i.val]?.getD 0

def typeFiveOutsideGroups (i : Fin 3) (j : Fin 4) : Fin 6 :=
  let rows : List (List (Fin 6)) := [[1,2,3,4],[0,2,3,5],[0,1,4,5]]
  ((rows[i.val]?.getD [])[j.val]?).getD 0

def typeFivePlaneFeasible (b c : BitVec 7) : Bool :=
  let x := typeFivePlaneVertex b c
  (List.finRange 3).all fun i => (List.finRange 4).any fun j =>
    !(typeFiveLowestEdgeWords b c x (typeFiveOutsideGroups i j)).isSome

end Lemmata.GF128Rank
