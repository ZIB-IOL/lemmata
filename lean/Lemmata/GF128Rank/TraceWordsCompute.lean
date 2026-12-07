module

public import Lemmata.GF128Rank.FieldWordOps

@[expose] public section

namespace Lemmata.GF128Rank

/-- The diagonal of the packed multiplication operator gives the field trace. -/
def traceWord (x : BitVec 7) : Bool :=
  (xorOfFn (n := 1) (fun i : Fin 7 => if (sliceWord x).getLsbD (8 * i.val) then 1 else 0)).getLsbD 0

/-- The form represented by a field element in the trace pairing. -/
def traceCovectorCalc (x : BitVec 7) : BitVec 7 :=
  packBits fun i : Fin 7 => traceWord (mulWord x ((1 : BitVec 7) <<< i.val))

/-- Images of the seven standard covectors under the inverse trace pairing. -/
def traceCovectorInv (f : BitVec 7) : BitVec 7 :=
  xorOfFn fun i : Fin 7 => if f.getLsbD i.val then
    ([1, 64, 32, 16, 8, 4, 2] : List (BitVec 7))[i.val]?.getD 0 else 0

/-- In the fixed basis the trace Gram matrix is a permutation matrix
equal to its inverse. -/
def traceCovector (x : BitVec 7) : BitVec 7 := traceCovectorInv x

def traceScaledMask (d x : BitVec 7) : BitVec 7 :=
  traceCovector (mulWord d x)

def traceScaledMasks : Array (Array (BitVec 7)) :=
  Array.ofFn fun d : Fin 128 => Array.ofFn fun x : Fin 128 => traceScaledMask ⟨d⟩ ⟨x⟩

@[inline] def traceScaledCached (d x : BitVec 7) : BitVec 7 :=
  traceScaledMasks[d.toNat]![x.toNat]!

@[csimp] theorem traceScaled_cache : @traceScaledMask = @traceScaledCached := by
  funext d x
  simp [traceScaledCached, traceScaledMasks, getElem!_pos, d.isLt, x.isLt]

def traceAxisColumn (d : BitVec 7) (j : Fin 7) : BitVec 7 :=
  mulWord (invWord d) (traceCovectorInv ((1 : BitVec 7) <<< j.val))

def traceAxisColumns : Array (Array (BitVec 7)) :=
  Array.ofFn fun d : Fin 128 => Array.ofFn fun j : Fin 7 => traceAxisColumn ⟨d⟩ j

@[inline] def traceAxisCached (d : BitVec 7) (j : Fin 7) : BitVec 7 :=
  traceAxisColumns[d.toNat]![j.val]!

@[csimp] theorem traceAxis_cache : @traceAxisColumn = @traceAxisCached := by
  funext d j
  simp [traceAxisCached, traceAxisColumns, getElem!_pos, d.isLt, j.isLt]

/-- Matrix-axis exchange, followed by conjugation by the reciprocal of the
normalized common term's trace representative. -/
def traceExchangeWord (common : BitVec 7) (w : BitVec 49) : BitVec 49 :=
  let d := traceCovectorInv common
  xorOfFn fun j : Fin 7 =>
    let originalColumn := packedColumn w j
    let column := traceAxisColumn d j
    let form := traceScaledMask d originalColumn
    packedAtom column form

end Lemmata.GF128Rank
