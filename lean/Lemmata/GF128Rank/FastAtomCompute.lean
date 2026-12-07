module

public import Lemmata.GF128Rank.FieldWordOps

@[expose] public section

namespace Lemmata.GF128Rank

def atomRowStarts : Array UInt64 :=
  Array.ofFn fun a : Fin 128 =>
    ((List.range 7).foldl (fun word i =>
      if a.val.testBit i then word ||| ((1 : UInt64) <<< (7 * i).toUInt64) else word) 0)

def packedAtomFast (a f : BitVec 7) : BitVec 49 :=
  ((atomRowStarts[a.toNat]! * f.toNat.toUInt64).toBitVec).setWidth 49

end Lemmata.GF128Rank
