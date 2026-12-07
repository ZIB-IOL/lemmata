module

public import Lemmata.GF128Rank.RankThreeFactorsCompute
public import Lemmata.GF128Rank.FastAtomCompute

@[expose] public section

namespace Lemmata.GF128Rank

def readFactorColumn (cols : Array (BitVec 7)) (j : Fin 7) : BitVec 7 :=
  cols[j.val]!

def cachedFirstFormTwo (cols : Array (BitVec 7)) (u v : BitVec 7) : BitVec 7 :=
  packBits fun j : Fin 7 => decide (readFactorColumn cols j = u ∨ readFactorColumn cols j = u ^^^ v)

def cachedFirstFormThree (cols : Array (BitVec 7)) (a b c : BitVec 7) : BitVec 7 :=
  packBits fun j : Fin 7 => inSpanTwo b c (readFactorColumn cols j ^^^ a)

def fastGroupRankTwoFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49) :=
  let cols := Array.ofFn (packedColumn w)
  let image := packedImage w
  image.flatMap fun u => image.filterMap fun v =>
    if u = 0 ∨ v = 0 ∨ u = v then none
    else
      let x := packedAtomFast u (cachedFirstFormTwo cols u v)
      let y := packedAtomFast v (cachedFirstFormTwo cols v u)
      if x ^^^ y = w then some (x, y) else none

def fastGroupRankThreeFactors (w : BitVec 49) : List (BitVec 49 × BitVec 49 × BitVec 49) :=
  let cols := Array.ofFn (packedColumn w)
  let image := packedImage w
  image.flatMap fun a => image.flatMap fun b => image.filterMap fun c =>
    if a == 0 || b == 0 || a == b || inSpanTwo a b c then none
    else
      let x := packedAtomFast a (cachedFirstFormThree cols a b c)
      let y := packedAtomFast b (cachedFirstFormThree cols b c a)
      let z := packedAtomFast c (cachedFirstFormThree cols c a b)
      if x ^^^ y ^^^ z == w then some (x, y, z) else none

end Lemmata.GF128Rank
