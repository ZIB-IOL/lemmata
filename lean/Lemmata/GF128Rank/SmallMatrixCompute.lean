module

public import Lemmata.GF128Rank.PackedOperators
public import Init.Data.UInt.Bitwise

@[expose] public section

namespace Lemmata.GF128Rank

@[inline] def matrixRow (w : UInt64) (i : UInt64) : UInt64 :=
  (w >>> (7 * i)) &&& 127

@[inline] def matrixRowSum (w selector : UInt64) : UInt64 :=
  (if selector &&& 1 != 0 then matrixRow w 0 else 0) ^^^
  (if selector &&& 2 != 0 then matrixRow w 1 else 0) ^^^
  (if selector &&& 4 != 0 then matrixRow w 2 else 0) ^^^
  (if selector &&& 8 != 0 then matrixRow w 3 else 0) ^^^
  (if selector &&& 16 != 0 then matrixRow w 4 else 0) ^^^
  (if selector &&& 32 != 0 then matrixRow w 5 else 0) ^^^
  (if selector &&& 64 != 0 then matrixRow w 6 else 0)

def matrixLeftProduct (a w : UInt64) : UInt64 :=
  let r0 := matrixRowSum w (a &&& 127)
  let r1 := matrixRowSum w ((a >>> 7) &&& 127)
  let r2 := matrixRowSum w ((a >>> 14) &&& 127)
  let r3 := matrixRowSum w ((a >>> 21) &&& 127)
  let r4 := matrixRowSum w ((a >>> 28) &&& 127)
  let r5 := matrixRowSum w ((a >>> 35) &&& 127)
  let r6 := matrixRowSum w ((a >>> 42) &&& 127)
  r0 ||| (r1 <<< 7) ||| (r2 <<< 14) ||| (r3 <<< 21) ||| (r4 <<< 28) ||| (r5 <<< 35) ||| (r6 <<< 42)

/-- Transposition in row-major packing. The thirteen masks are the diagonals,
whose entries move by multiples of six bit positions. -/
def matrixTranspose (w : UInt64) : UInt64 :=
  ((w &&& (0x40000000000 : UInt64)) >>> 36) |||
  ((w &&& (0x80800000000 : UInt64)) >>> 30) |||
  ((w &&& (0x101010000000 : UInt64)) >>> 24) |||
  ((w &&& (0x202020200000 : UInt64)) >>> 18) |||
  ((w &&& (0x404040404000 : UInt64)) >>> 12) |||
  ((w &&& (0x808080808080 : UInt64)) >>> 6) |||
  (w &&& (0x1010101010101 : UInt64)) |||
  ((w &&& (0x20202020202 : UInt64)) <<< 6) |||
  ((w &&& (0x404040404 : UInt64)) <<< 12) |||
  ((w &&& (0x8080808 : UInt64)) <<< 18) |||
  ((w &&& (0x101010 : UInt64)) <<< 24) |||
  ((w &&& (0x2020 : UInt64)) <<< 30) |||
  ((w &&& (0x40 : UInt64)) <<< 36)

@[inline] def matrixWord (w : BitVec 49) : UInt64 := w.toNat.toUInt64

@[inline] def ofMatrixWord (w : UInt64) : BitVec 49 := w.toBitVec.setWidth 49

def fastProjectMatrix (p qt w : UInt64) : UInt64 :=
  matrixTranspose (matrixLeftProduct qt (matrixTranspose (matrixLeftProduct p w)))

@[inline] def applyTransposedFast (wt : UInt64) (x : BitVec 7) : BitVec 7 :=
  (matrixRowSum wt x.toNat.toUInt64).toBitVec.setWidth 7

/-- A matrix-vector product is a selected sum of the transposed rows. -/
@[inline] def applyWordFast (w : BitVec 49) (x : BitVec 7) : BitVec 7 :=
  applyTransposedFast (matrixTranspose (matrixWord w)) x

end Lemmata.GF128Rank
