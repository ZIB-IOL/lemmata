module

public import Lemmata.GF128Rank.GroupedLowRankCompute

@[expose] public section

namespace Lemmata.GF128Rank

def censusTags (seed words : List (BitVec 49)) : List (BitVec 49) :=
  words.map (reduceEchelon (buildEchelon seed))

/-- The first test uses the rank of the low-rank quotient classes.
The incidence test resolves any remaining split. -/
def checkRank14Census (seed census : List (BitVec 49)) : Bool :=
  let low := filterSplitCensus seed census
  decide ((buildEchelon (censusTags seed low)).length ≤ 2) ||
    (low.all (fun w => packedExactRank w == 2) &&
      checkIncidences (incidenceEntriesFromWords seed low))

def sumPackedWords (xs : List (BitVec 49)) : BitVec 49 := xs.foldr (· ^^^ ·) 0

def groupSumWords (groups : SplitBox) : List (BitVec 49) :=
  groups.map (fun opts => sumPackedWords (opts.headD []))

def checkGroupSumComplement (groups : SplitBox) (field : List (BitVec 49)) : Bool :=
  groups.all (fun opts => opts.all (fun atoms => sumPackedWords atoms == sumPackedWords (opts.headD []))) &&
    checkSplitComplement (groupSumWords groups) field

end Lemmata.GF128Rank
