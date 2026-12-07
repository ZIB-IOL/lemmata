module

public import Lemmata.GF128Rank.MatrixRankNativeCompute

public import Lemmata.GF128Rank.TypeThreeEdgesCompute
public import Lemmata.GF128Rank.Rank13StarCompute
public import Lemmata.GF128Rank.FastRankTwoCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- In type 3 the third inner edge has rank one, and the exterior
edges have ranks two, three and three. -/
def typeThreeTriangleRanks (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  packedExactRank (t.edge03 a) == 2 && packedExactRank (t.edge13 a) == 3 &&
    packedExactRank (t.edge23 a) == 3

def typeThreeTriangles (a : Rank13Anchor) : List Rank13Triangle :=
  let c01 := distinctEdges (commonRankTwoEdges a.x0 a.x1 a.common)
  let c02 := distinctEdges (commonRankTwoEdges a.x0 a.x2 a.common)
  let c12 := distinctEdges (commonRankOneEdges a.x1 a.x2 a.common)
  let r0 := residualWord a.x0 a.common
  let r1 := residualWord a.x1 a.common
  let r2 := residualWord a.x2 a.common
  c01.flatMap fun p =>
    let s0 := r0 ^^^ p
    let s1 := r1 ^^^ p
    let remaining := c12.filter fun r => matrixRankNative (s1 ^^^ r) == 3
    c02.flatMap fun q =>
      if matrixRankTwoExactly (s0 ^^^ q) then
        let s2 := r2 ^^^ q
        remaining.filterMap fun r =>
          if matrixRankNative (s2 ^^^ r) == 3 then some ⟨p,q,r⟩ else none
      else []

end Lemmata.GF128Rank
