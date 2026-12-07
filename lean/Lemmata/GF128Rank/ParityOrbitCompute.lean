module

public import Lemmata.GF128Rank.PackedCodesCompute

@[expose] public section

namespace Lemmata.GF128Rank

/-- A supplied parity-check equivalence and its inverse. Each four-bit field
encodes the image of one basis vector. -/
structure ParityOrbitRow where
  tail : List Nat
  index : Nat
  map : BitVec 16
  inverse : BitVec 16

def unpackMaskMap (a : BitVec 16) (i : Fin 4) : BitVec 4 :=
  a.extractLsb' (4 * i.val) 4

def checkParityOrbitRow (reps : List (List Nat)) (row : ParityOrbitRow) : Bool :=
  match reps[row.index]? with
  | none => false
  | some dst => checkColumnEquivalence (parityColumns (row.tail.map (BitVec.ofNat 4)))
      (parityColumns (dst.map (BitVec.ofNat 4))) (unpackMaskMap row.map) (unpackMaskMap row.inverse)

def checkParityOrbitShard (reps : List (List Nat)) (a b : Nat) (rows : List ParityOrbitRow) : Bool :=
  rows.map ParityOrbitRow.tail == (sortedMask 3 16 b).map (fun xs => a :: b :: xs) &&
    rows.all (checkParityOrbitRow reps)

end Lemmata.GF128Rank
