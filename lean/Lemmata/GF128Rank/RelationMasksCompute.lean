module

public import Lemmata.GF128Rank.PackedPrimitives

@[expose] public section

namespace Lemmata.GF128Rank

/-- Sorted multisets of nonzero projection masks. -/
def sortedProjectionWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | length + 1, lower =>
    (List.range' lower (8 - lower)).flatMap fun head =>
      (sortedProjectionWords length head).map (List.cons head)

def relationMasks (columns : List (BitVec 3)) (weight : Nat) : List (BitVec 7) :=
  (List.ofFn fun i : Fin 128 => (⟨i⟩ : BitVec 7)).filter fun w =>
    let bits := List.ofFn (fun j : Fin 7 => w.getLsbD j.val)
    bits.count true == weight &&
      (xorOfFn fun j : Fin 7 => if w.getLsbD j.val then columns[j.val]?.getD 0 else 0) == 0

def checkRepeatedProjectionCounts (columns : List (BitVec 3)) : Bool :=
  let n₂ := (relationMasks columns 2).length
  let n₃ := (relationMasks columns 3).length
  (n₂ != 1 || decide (6 ≤ n₃)) && (n₂ != 2 || decide (4 ≤ n₃))

def repeatedProjectionShard (a : Nat) : Bool :=
  (sortedProjectionWords 6 a).all fun rest =>
    checkRepeatedProjectionCounts ((a :: rest).map (BitVec.ofNat 3))

end Lemmata.GF128Rank
