module

public import Lemmata.GF128Rank.TraceWordsCompute

@[expose] public section

namespace Lemmata.GF128Rank

def imagePlaneRepresentatives : List (BitVec 7) :=
  [2,4,6,8,10,12,14,16,22,24,28,30,32,38,40,44,48,50,58,66,88]

def typeFiveCommonWord (r f g : BitVec 7) : BitVec 49 :=
  packedAtom 1 f ^^^ packedAtom r g

structure TypeFiveCommonPeer where
  traceParameter : BitVec 7
  image : BitVec 7
  first : BitVec 7
  second : BitVec 7

/-- Propose the normalization of the adjoint's image by taking each
nonzero image word in turn to one. -/
def typeFiveCommonPeers (r f g : BitVec 7) : List TypeFiveCommonPeer :=
  let a := traceCovectorInv f
  let b := traceCovectorInv g
  [a,b,a ^^^ b].filterMap fun d =>
    if d == 0 then none
    else
      let x := mulWord (invWord d) a
      let y := mulWord (invWord d) b
      let F := traceCovector d
      let G := traceCovector (mulWord d r)
      (((imagePlaneRepresentatives.find? fun q => (x == q || y == q || x ^^^ y == q)))).map fun q =>
        let f' := (if x != q then F else 0) ^^^ (if y != q then G else 0)
        let g' := (if x != 1 then F else 0) ^^^ (if y != 1 then G else 0)
        ⟨F,q,f',g'⟩

def checkTypeFiveCommonPeer (common : BitVec 49) (p : TypeFiveCommonPeer) : Bool :=
  if traceCovectorInv p.traceParameter == 0 || !imagePlaneRepresentatives.contains p.image then false
  else
    let other := typeFiveCommonWord p.image p.first p.second
    other.toNat < common.toNat && traceExchangeWord p.traceParameter common == other

def typeFiveTraceFirst (r f g : BitVec 7) : Bool :=
  let common := typeFiveCommonWord r f g
  !(typeFiveCommonPeers r f g).any (checkTypeFiveCommonPeer common)

end Lemmata.GF128Rank
