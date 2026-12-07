module

public import Lemmata.GF128Rank.ProjectedRank14Compute
public import Lemmata.GF128Rank.Rank13CensusCompute
public import Lemmata.GF128Rank.Rank13BoxesCompute
public import Lemmata.GF128Rank.TracePeerCompute

@[expose] public section

namespace Lemmata.GF128Rank

def rank13TrianglesHash (x : Rank13Anchor) : List Rank13Triangle :=
  let edge a b := Std.HashSet.ofList (commonRankTwoEdges a b x.common)
  let c01 := (edge x.x0 x.x1).toList
  let c02 := (edge x.x0 x.x2).toList
  let c12 := (edge x.x1 x.x2).toList
  let c03 := edge x.x0 x.x3
  let c13 := edge x.x1 x.x3
  let c23 := edge x.x2 x.x3
  let r0 := residualWord x.x0 x.common
  let r1 := residualWord x.x1 x.common
  let r2 := residualWord x.x2 x.common
  c01.flatMap fun a =>
    let q0 := r0 ^^^ a
    let q1 := r1 ^^^ a
    c02.flatMap fun b =>
      if c03.contains (q0 ^^^ b) then
        let q2 := r2 ^^^ b
        c12.filterMap fun d =>
          if c13.contains (q1 ^^^ d) && c23.contains (q2 ^^^ d) then some ⟨a,b,d⟩ else none
      else []

def normalizeRank13Triangle (a : Rank13Anchor) (t : Rank13Triangle) : Rank13Triangle :=
  let s := t.traceExchanged a.common
  if s.orderKey < t.orderKey && checkTracePeer a t s then s else t

def rank13ProjectedTriangles (a : Rank13Anchor) : List Rank13Triangle :=
  ((rank13TrianglesHash a).map (normalizeRank13Triangle a)).eraseDups

def checkRank13ProjectedSplits (fixed : List SearchWord) (hits : List ProjectedHit) :
    SplitBox → Bool
  | [] => checkRank13Census fixed (hits.map ProjectedHit.word)
  | g :: gs =>
    g.all fun atoms => checkRank13ProjectedSplits (fixed ++ atoms) (retainSplitHits atoms hits) gs

def checkRank13ProjectedBox (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  let groups := rank13SplitBox a t
  let shifts := (rank14FieldShifts [a.x0,a.x1,a.x2,a.x3]).map sliceWord
  let hits := projectedHits 3 groups shifts
  checkGroupSumComplement groups shifts &&
    hits.all (fun h => !packedSmallRank 1 h.word) &&
    checkRank13ProjectedSplits [] hits groups

def checkRank13ProjectedAnchor (a : Rank13Anchor) : Bool :=
  (rank13ProjectedTriangles a).all (checkRank13ProjectedBox a)

end Lemmata.GF128Rank
