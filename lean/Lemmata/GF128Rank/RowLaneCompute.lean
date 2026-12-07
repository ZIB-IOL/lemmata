module

public import Lemmata.GF128Rank.ProjectedSearchPlanCompute

@[expose] public section

namespace Lemmata.GF128Rank

structure RowLanes where
  a : UInt64
  b : UInt64
  c : UInt64

@[inline] def packEight (a b c d e f g h : UInt64) : UInt64 :=
  (a &&& (127 : UInt64)) ||| ((b &&& (127 : UInt64)) <<< 8) ||| ((c &&& (127 : UInt64)) <<< 16) ||| ((d &&& (127 : UInt64)) <<< 24) |||
  ((e &&& (127 : UInt64)) <<< 32) ||| ((f &&& (127 : UInt64)) <<< 40) ||| ((g &&& (127 : UInt64)) <<< 48) ||| ((h &&& (127 : UInt64)) <<< 56)

def packRowLanes (choices : List UInt64) : RowLanes :=
  let choices := choices.toArray
  let row (i : UInt64) :=
    packEight (matrixRow (choices[0]?.getD 0) i) (matrixRow (choices[1]?.getD 0) i)
      (matrixRow (choices[2]?.getD 0) i) (matrixRow (choices[3]?.getD 0) i)
      (matrixRow (choices[4]?.getD 0) i) (matrixRow (choices[5]?.getD 0) i)
      (matrixRow (choices[6]?.getD 0) i) (matrixRow (choices[7]?.getD 0) i)
  ⟨row 0,row 1,row 2⟩

@[inline] def laneZeros (w : UInt64) : UInt64 :=
  ~~~(w + 0x7f7f7f7f7f7f7f7f) &&& 0x8080808080808080

@[inline] def repeatByte (row : UInt64) : UInt64 :=
  (row &&& (127 : UInt64)) * 0x0101010101010101

@[inline] def matchRowLanes (rows : RowLanes) (start : UInt64) : UInt64 :=
  if start >>> 21 != 0 then ~~~0 else
    let a := rows.a ^^^ repeatByte (matrixRow start 0)
    let b := rows.b ^^^ repeatByte (matrixRow start 1)
    let c := rows.c ^^^ repeatByte (matrixRow start 2)
    laneZeros a ||| laneZeros b ||| laneZeros c ||| laneZeros (a ^^^ b) |||
      laneZeros (a ^^^ c) ||| laneZeros (b ^^^ c) ||| laneZeros (a ^^^ b ^^^ c)

end Lemmata.GF128Rank
