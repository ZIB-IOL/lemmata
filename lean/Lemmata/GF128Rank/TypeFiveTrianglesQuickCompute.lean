module

public import Lemmata.GF128Rank.MatrixRankNativeCompute

public import Lemmata.GF128Rank.TypeFiveTrianglesCompute
public import Std.Data.HashSet.Basic

@[expose] public section

namespace Lemmata.GF128Rank

def typeFiveCachedFirstEdges (q : BitVec 49) (pCache qCache : DirectEdgeCache) : List (BitVec 49) :=
  let rank := matrixRankNative q
  let edges := rankTwoEdgesAtNeighbor rank pCache qCache
  if rank == 6 then edges else edges.filter fun e => matrixRankNative (q ^^^ e) ≤ 4

def typeFiveQuickFirstEdges (p q : BitVec 49) : List (BitVec 49) :=
  typeFiveCachedFirstEdges q (prepareDirectEdges p) (prepareDirectEdges q)

/-- When the second vertex has rank six, calculate the third common-edge
list once and filter it before traversing the second edge. -/
def typeFiveTrianglesQuick (x : Fin 4 → BitVec 7) (common : BitVec 49)
    (allowed : Fin 6 → BitVec 49 → Bool) : List Rank13Triangle :=
  let p0 := typeFiveResidual x common 0
  let p1 := typeFiveResidual x common 1
  let p2 := typeFiveResidual x common 2
  let p3 := typeFiveResidual x common 3
  if matrixRankNative p1 == 6 then
    let cache0 := prepareDirectEdges p0
    let cache1 := prepareDirectEdges p1
    let e01 := (typeFiveCachedFirstEdges p1 cache0 cache1).filter (allowed 0)
    if e01.isEmpty then [] else
    let cache2 := prepareDirectEdges p2
    let e02 := (typeFiveCachedFirstEdges p2 cache0 cache2).filter (allowed 1)
    if e02.isEmpty then [] else
    let e12 := (typeFiveCachedFirstEdges p2 cache1 cache2).filter (allowed 3)
    if e12.isEmpty then [] else
    e01.flatMap fun a =>
      let q := p1 ^^^ a
      let ds := e12.filter fun d =>
        let e := q ^^^ d
        matrixRankTwoExactly e && matrixRankNative (p3 ^^^ e) ≤ 4 && allowed 4 e
      if ds.isEmpty then [] else
      e02.flatMap fun b =>
        let c := p0 ^^^ a ^^^ b
        if matrixRankTwoExactly c && matrixRankNative (p3 ^^^ c) ≤ 4 && allowed 2 c then
          let r := p2 ^^^ b
          ds.filterMap fun d =>
            let e := r ^^^ d
            if matrixRankTwoExactly e && allowed 5 e then some ⟨a,b,d⟩ else none
        else []
  else typeFiveTrianglesFiltered x common allowed

end Lemmata.GF128Rank
