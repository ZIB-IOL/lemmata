module

public import Lemmata.GF128Rank.SmallMatrixCompute
public import Lemmata.GF128Rank.FastAtomCompute
public import Lemmata.GF128Rank.FastRankTwoCompute
public import Lemmata.GF128Rank.WordLogCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- Use one of the first packed rows when available. The highest set bit
provides a nonzero row in the remaining case. -/
@[inline] def selectPivotRow (w : UInt64) : UInt64 :=
  let first := matrixRow w 0
  if first != 0 then first else
  let second := matrixRow w 1
  if second != 0 then second else
  let third := matrixRow w 2
  if third != 0 then third else
  matrixRow w (wordLog w / 7)

/-- Highest set bit of a seven-bit row, with zero mapped to zero. -/
@[inline] def rowLog (r : UInt64) : UInt64 :=
  if r ≥ 16 then
    if r ≥ 64 then 6 else if r ≥ 32 then 5 else 4
  else if r ≥ 4 then if r ≥ 8 then 3 else 2 else if r ≥ 2 then 1 else 0

@[inline] def pivotRowWord (w : BitVec 49) : BitVec 7 :=
  (selectPivotRow (matrixWord w)).toBitVec.setWidth 7

@[inline] def pivotColumnWord (w : BitVec 49) (r : BitVec 7) : BitVec 7 :=
  (matrixRow (matrixTranspose (matrixWord w)) (rowLog r.toNat.toUInt64)).toBitVec.setWidth 7

@[inline] def clearSelectedRow (w r : UInt64) : UInt64 :=
  w ^^^ (((w >>> rowLog r) &&& 0x40810204081) * r)

/-- The selected column is spaced by seven bits. Multiplying by the
selected row places disjoint copies of that row at the selected positions. -/
@[inline] def clearPivotWord (w : UInt64) : UInt64 :=
  clearSelectedRow w (selectPivotRow w)

@[inline] def clearMatrixPivot (w : BitVec 49) : BitVec 49 :=
  ofMatrixWord (clearPivotWord (matrixWord w))

@[inline] def matrixRankTwoWord (word : UInt64) : Bool :=
  if word == 0 then true else
    let next := clearPivotWord word
    next == 0 || clearPivotWord next == 0

def matrixRankFuel (w : BitVec 49) : Nat → Nat
  | 0 => 0
  | n+1 => if w == 0 then 0 else matrixRankFuel (clearMatrixPivot w) n + 1

def matrixRankWordLoop (w : UInt64) (count : Nat) : Nat → Nat
  | 0 => count
  | n+1 => if w == 0 then count else matrixRankWordLoop (clearPivotWord w) (count + 1) n

@[inline] def matrixRankNative (w : BitVec 49) : Nat :=
  matrixRankWordLoop (matrixWord w) 0 7

def matrixRankTwoExactly (w : BitVec 49) : Bool :=
  let word := matrixWord w
  if word == 0 then false else
    let next := clearPivotWord word
    next != 0 && clearPivotWord next == 0

end Lemmata.GF128Rank
