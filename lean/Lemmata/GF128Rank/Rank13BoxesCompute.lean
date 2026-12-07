module

public import Lemmata.GF128Rank.GroupedZeroCompute
public import Lemmata.GF128Rank.Rank13StarCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- Canonically order the two atoms of a rank-two splitting. -/
def orderedPair (a b : BitVec 49) : List (BitVec 49) :=
  if a.toNat ≤ b.toNat then [a, b] else [b, a]

def edgeSplits (w : BitVec 49) : List (List (BitVec 49)) :=
  ((packedRankTwoFactors w).map fun p => orderedPair p.1 p.2).eraseDups

def rank13SplitBox (anchor : Rank13Anchor) (tri : Rank13Triangle) : SplitBox :=
  (tri.edges anchor).map edgeSplits ++ [[[packedAtom 1 anchor.common]]]

end Lemmata.GF128Rank
