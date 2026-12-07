module

public import Lemmata.GF128Rank.EdgeCompute
public import Lemmata.GF128Rank.PackedOperators

@[expose] public section

namespace Lemmata.GF128Rank

def operatorActionTable (w : BitVec 49) : List (BitVec 7 × BitVec 7) :=
  List.ofFn (fun x : Fin 128 => (⟨x⟩, applyWord w ⟨x⟩))

def directEdgeEquations (table : List (BitVec 7 × BitVec 7)) (a b : BitVec 7) :
    List (BitVec 7 × Bool) :=
  table.filterMap fun (x,y) =>
    if y == 0 || y == a || y == b || y == a ^^^ b then some (x, y == a || y == a ^^^ b)
    else none

def checkRankTwoDirect (P E : BitVec 49) : Bool :=
  packedExactRank E == 2 && packedExactRank P == 2 + packedExactRank (P ^^^ E)

/-- Candidate rank-two direct summands of any packed binary operator.
The covectors are found by intersecting the preimage constraints. -/
def rankTwoDirectEdges (P : BitVec 49) : List (BitVec 49) :=
  let img := (packedImage P).filter (· != 0)
  let table := operatorActionTable P
  img.flatMap fun a => img.flatMap fun b =>
    if a == b then [] else
    (formsSolving (directEdgeEquations table a b)).flatMap fun f =>
      (formsSolving (directEdgeEquations table b a)).filterMap fun g =>
        let E := packedAtom a f ^^^ packedAtom b g
        if checkRankTwoDirect P E then some E else none

end Lemmata.GF128Rank
