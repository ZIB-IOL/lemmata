module

public import Lemmata.GF128Rank.EdgeCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- The residual-rank condition at one vertex as an equation for the
second form of the common group. -/
def typeFiveCommonEquation (vertex secondColumn firstForm : BitVec 7) : BitVec 7 × Bool :=
  let a := invWord vertex
  let b := mulWord a secondColumn
  let l := paritySeven (firstForm &&& a)
  let m := paritySeven (firstForm &&& b)
  ((if l then 0 else b) ^^^ (if m then a else 0), !l)

def typeFiveSecondForms (vertices : List (BitVec 7)) (secondColumn firstForm : BitVec 7) :
    List (BitVec 7) :=
  formsSolving (vertices.map fun u => typeFiveCommonEquation u secondColumn firstForm)

end Lemmata.GF128Rank
