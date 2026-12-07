module

public import Lemmata.GF128Rank.EdgeCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The rank-one edge form must kill the two kernels and take the value one
on both preimages of its column. -/
def edgeOneEquations (x y a : BitVec 7) : List (BitVec 7 × Bool) :=
  let k := invWord x
  let l := invWord y
  [(k, false), (l, false), (mulWord k a, true), (mulWord l a, true)]

def commonRankOneEdges (x y common : BitVec 7) : List (BitVec 49) :=
  (edgeColumns x y common).flatMap fun a =>
    (formsSolving (edgeOneEquations x y a)).map (packedAtom a)

end Lemmata.GF128Rank
