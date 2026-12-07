module

public import Lemmata.GF128Rank.TraceWordsCompute
public import Lemmata.GF128Rank.Rank13StarCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- A trace peer is compared on all six edges in the same anchor order. -/
def checkTracePeer (a : Rank13Anchor) (t s : Rank13Triangle) : Bool :=
  traceCovectorInv a.common != 0 && (t.edges a).map (traceExchangeWord a.common) == s.edges a

end Lemmata.GF128Rank
