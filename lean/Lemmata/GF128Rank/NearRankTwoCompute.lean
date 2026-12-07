module

public import Lemmata.GF128Rank.DirectEdgesCompute
public import Lemmata.GF128Rank.MatrixRankNativeCompute
public import Lemmata.GF128Rank.Residual13Compute
public import Lemmata.GF128Rank.TraceWordsCompute
public import Lemmata.GF128Rank.ProjectedAtomsCompute

@[expose] public section

namespace Lemmata.GF128Rank

def pullbackWord (P : BitVec 49) (h : BitVec 7) : BitVec 7 :=
  packBits fun j => codeDot h (packedColumn P j)

def nearEdgeEquations (P : BitVec 49) (a b : BitVec 7) :
    List (Bool × Bool × BitVec 7) :=
  (allFieldWords.filterMap fun h =>
    let rhs := pullbackWord P h
    let x := codeDot h a
    let y := codeDot h b
    if rhs == 0 || !(x || y) then none else some (x, y, rhs)).eraseDups

def checkRankThreeSplit (P E : BitVec 49) : Bool :=
  matrixRankTwoExactly E && matrixRankTwoExactly (P ^^^ E)

/-- Enumerate rank-two summands of a rank-three word with image contained
in the image of the word. One linear equation determines one form. -/
def rankThreeImageSplits (P : BitVec 49) : List (BitVec 49) :=
  let image := (packedImage P).filter (· != 0)
  image.flatMap fun a => image.flatMap fun b =>
    if a == b then [] else (nearEdgeEquations P a b).flatMap fun (x,y,rhs) =>
      allFieldWords.filterMap fun w =>
        let f := if x then (if y then rhs ^^^ w else rhs) else w
        let g := if x then w else rhs
        let E := packedAtom a f ^^^ packedAtom b g
        if checkRankThreeSplit P E then some E else none

/-- Both image orientations cover every sum of two rank-two operators
whose sum has rank three. -/
def rankThreeTwoSplits (P : BitVec 49) : List (BitVec 49) :=
  (rankThreeImageSplits P ++
    (rankThreeImageSplits (traceExchangeWord 1 P)).map (traceExchangeWord 1)).eraseDups

end Lemmata.GF128Rank
