module

public import Lemmata.GF128Rank.GroupedZeroCompute
public import Lemmata.GF128Rank.SmallRankCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- Recognize the external words for one actual splitting within a shared
census, provided the chosen fields and the seed span the required sum. -/
def filterSplitCensus (seed : List (BitVec 49)) (census : List (BitVec 49)) : List (BitVec 49) :=
  let small := buildEchelon seed
  let large := buildEchelon (addPackedSlices seed)
  census.filter fun w => reduceEchelon small w != 0 && reduceEchelon large w == 0

def checkSplitComplement (seed field : List (BitVec 49)) : Bool :=
  checkSamePackedSpan (seed ++ field) (addPackedSlices seed)

end Lemmata.GF128Rank
