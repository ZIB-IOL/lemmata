module

public import Lemmata.GF128Rank.ProjectedTagsCompute
public import Lemmata.GF128Rank.Rank14EnumerationCompute
public import Lemmata.GF128Rank.TypeFivePlaneFeasibleCompute
public import Lemmata.GF128Rank.TypeFiveTrianglesQuickCompute

@[expose] public section

namespace Lemmata.GF128Rank

def sortTypeThreeBox (groups : SplitBox) : SplitBox :=
  match groups with
  | [g0,g1,g2,g3,g4,g5,g6] => [g0,g1,g2,g3,g6,g4,g5]
  | _ => groups

def retainSplitHits (atoms : List SearchWord) (hits : List ProjectedHit) : List ProjectedHit :=
  let subsums := spanWords atoms
  hits.filterMap fun hit =>
    match hit.contributions with
    | [] => none
    | v :: vs =>
      if subsums.contains v then some {hit with contributions := vs} else none

/-- Each compatible contribution keeps its field shift. Once these shifts
span at most two dimensions, no refinement can supply three quotient tags. -/
def checkRank14ProjectedHits (fixed : List SearchWord) (hits : List ProjectedHit) :
    SplitBox → Bool
  | [] => checkRank14Census fixed (hits.map ProjectedHit.word)
  | g :: gs =>
    packedRankLETwo (hits.map ProjectedHit.shift) ||
      g.all fun atoms => checkRank14ProjectedHits (fixed ++ atoms) (retainSplitHits atoms hits) gs

def checkRank14ProjectedBox (groups : SplitBox) (field : List (BitVec 7)) : Bool :=
  let shifts := field.map sliceWord
  checkGroupSumComplement groups shifts &&
    (checkProjectedTags groups shifts || checkRank14ProjectedHits [] (projectedHits 2 groups shifts) groups)

def typeThreeProjectedAnchor (a : Rank13Anchor) (field : List (BitVec 7)) : Bool :=
  (typeThreeTriangles a).all fun t => !typeThreeTraceFirst a t ||
    checkRank14ProjectedBox (sortTypeThreeBox (typeThreeGroupBox a t)) field

def typeThreeProjectedPlane (vertices : List (BitVec 7)) : Bool :=
  let field := rank14FieldShifts vertices
  (typeThreeAnchors vertices).all fun a => typeThreeProjectedAnchor a field

def typeFiveProjectedAnchor (vertices : List (BitVec 7)) (r f g : BitVec 7)
    (field : List (BitVec 7)) (filters : EdgeFilterCache) : Bool :=
  let common := typeFiveCommonWord r f g
  if !typeFiveTraceFirst r f g then true else
  let x := typeFiveOrderedVertex vertices common
  if matrixRankTwoExactly common && rankSixVertex common (x 0) then
    let data := edgeFilterFromCache vertices filters x
    (typeFiveTrianglesQuick x common (typeFiveAllowedFrom data)).all fun t =>
      checkRank14ProjectedBox (typeFiveGroupBox x common t) field
  else true

def typeFiveProjectedPlane (vertices : List (BitVec 7)) : Bool :=
  if typeFivePlaneFeasible (vertices[1]?.getD 0) (vertices[2]?.getD 0) then
    let field := rank14FieldShifts vertices
    let filters := cacheEdgeFilters vertices
    imagePlaneRepresentatives.all fun r =>
      allFieldWords.all fun f =>
        (typeFiveSecondForms vertices r f).all fun g => typeFiveProjectedAnchor vertices r f g field filters
  else true

end Lemmata.GF128Rank
