module

public import Lemmata.GF128Rank.PackedOperators

@[expose] public section

namespace Lemmata.GF128Rank

/-- The mask evaluations in a binary generator matrix. -/
def maskDot {d : Nat} (a b : BitVec d) : Bool :=
  (xorOfFn (n := 1) (fun i : Fin d => if (a &&& b).getLsbD i.val then 1 else 0)).getLsbD 0

/-- List the small masks in order. -/
def maskWords (d : Nat) : List (BitVec d) :=
  (List.range (2 ^ d)).map (BitVec.ofNat d)

/-- Systematic parity-check form: four unit columns followed by five
nonzero columns. -/
def parityColumns (tail : List (BitVec 4)) : List (BitVec 4) :=
  [1, 2, 4, 8] ++ tail

/-- The five systematic generator rows for a parity-check column list. -/
def systematicGenerator (tail : Fin 5 → BitVec 4) : List (BitVec 5) :=
  (List.ofFn fun i : Fin 4 => packBits fun j : Fin 5 => (tail j).getLsbD i.val) ++
  (List.ofFn fun i : Fin 5 => (1 : BitVec 5) <<< i.val)

/-- Apply a linear transformation specified by the images of binary basis vectors. -/
def transformMask {d e : Nat} (images : Fin d → BitVec e) (x : BitVec d) : BitVec e :=
  xorOfFn fun i => if x.getLsbD i.val then images i else 0

/-- Check the inverse on basis vectors. -/
def checkMaskInverse {d : Nat} (images inverse : Fin d → BitVec d) : Bool :=
  (List.finRange d).all fun i => transformMask inverse (images i) == ((1 : BitVec d) <<< i.val)

def insertMask {d : Nat} (w : BitVec d) : List (BitVec d) → List (BitVec d)
  | [] => [w]
  | a :: xs => if w.toNat ≤ a.toNat then w :: a :: xs else a :: insertMask w xs

def sortMasks {d : Nat} : List (BitVec d) → List (BitVec d)
  | [] => []
  | a :: xs => insertMask a (sortMasks xs)

/-- An equivalence certificate for parity-check or generator column lists. -/
def checkColumnEquivalence {d : Nat} (xs ys : List (BitVec d))
    (images inverse : Fin d → BitVec d) : Bool :=
  checkMaskInverse images inverse && sortMasks (xs.map (transformMask images)) == sortMasks ys

/-- Ascending lists of masks between a lower bound and the field-size bound. -/
def sortedMask (tails upper lower : Nat) : List (List Nat) :=
  match tails with
  | 0 => [[]]
  | n + 1 => (List.range' lower (upper - lower)).flatMap fun a =>
      (sortedMask n upper a).map (a :: ·)

/-- Restore the pivot bit when taking an inverse residual step. -/
def liftMask {d : Nat} (inside : Bool) (x : BitVec d) : BitVec (d + 1) :=
  (x.setWidth (d + 1) <<< 1) ||| (if inside then 1 else 0)

/-- Add an anchored support with the first residual label fixed at zero. -/
def liftColumns {d : Nat} (outside inside : List (BitVec d)) : List (BitVec (d + 1)) :=
  1 :: inside.map (liftMask true) ++ outside.map (liftMask false)

end Lemmata.GF128Rank
