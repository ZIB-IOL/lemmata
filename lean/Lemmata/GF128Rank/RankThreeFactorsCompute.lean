module

public import Lemmata.GF128Rank.PackedOperators

@[expose] public section

namespace Lemmata.GF128Rank

/-- The selected coefficient of an image vector is one exactly when adding
that vector gives a point in the span of the other two. -/
def packedFirstFormThree (w : BitVec 49) (a b c : BitVec 7) : BitVec 7 :=
  packBits fun j : Fin 7 => inSpanTwo b c (packedColumn w j ^^^ a)

/-- Enumerate each ordered factorization using a basis of the column image. -/
def packedRankThreeFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49 × BitVec 49) :=
  let img := packedImage w
  img.flatMap fun a => img.flatMap fun b => img.filterMap fun c =>
    if a == 0 || b == 0 || a == b || inSpanTwo a b c then none
    else
      let x := packedAtom a (packedFirstFormThree w a b c)
      let y := packedAtom b (packedFirstFormThree w b c a)
      let z := packedAtom c (packedFirstFormThree w c a b)
      if x ^^^ y ^^^ z == w then some (x, y, z) else none

end Lemmata.GF128Rank
