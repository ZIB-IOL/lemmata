module

public import Lemmata.TspBounds.TspKit.PrismQuadratic

@[expose] public section

namespace Lemmata.TspBounds

/-! Primitive integer tests for signed rank-one columns. Each
coordinate is stored with a common shift, cancelled exactly. -/
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein FiniteCheck
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Col := Fin 11

def coord (z l i : ℕ) :=
  Nat.land (Nat.shiftRight z (Nat.mul 28 (Nat.add (Nat.mul 13 l) i))) 268435455
def positive (z l : ℕ) :=
  Nat.beq (Nat.land (Nat.shiftRight z (Nat.add 4004 l)) 1) 1
def other (z l j : ℕ) :=
  let v := coord z l j
  bif positive z l then v else Nat.sub 268435456 v
def sampleSum (z i : ℕ) := add 11 fun l => coord z l i
def otherSum (z j : ℕ) := add 11 fun l => other z l j
def gram (z i j : ℕ) :=
  add 11 fun l => Nat.mul (coord z l i) (other z l j)
def entryTest (z i j value : ℕ) :=
  Nat.ble (Nat.add (Nat.mul rho value)
    (Nat.mul (10*center) (Nat.add (sampleSum z i) (otherSum z j))))
    (Nat.add (110*center^2 + rho*10*pad + tol) (Nat.mul 10 (gram z i j)))

def square (u : ℕ) :=
  Nat.sub (Nat.add (Nat.mul u u) (4*center^2)) (Nat.mul (4*center) u)
def bill (z i j : ℕ) :=
  add 11 fun l =>
    bif positive z l then square (Nat.add (coord z l i) (coord z l (Nat.add 8 j))) else 0
def billTest (z i j : ℕ) :=
  Nat.ble (Nat.mul (90*gamma*1000000) (bill z i j))
    (Nat.mul (Nat.add (Nat.mul (surcharge i j) 1000000) (13*90*gamma)) (S*S))

def matrixTest (D : Data) (x y : ℕ) :=
  let z := D.v x y
  (every 8 fun i => every 8 fun j => entryTest z i j (blockT D x y i j)) &&
  (every 8 fun i => every 5 fun j =>
    entryTest z i (Nat.add 8 j) (blockB D x y i j) && billTest z i j) &&
  (every 5 fun i => every 5 fun j =>
    entryTest z (Nat.add 8 i) (Nat.add 8 j) (blockC D x y i j))

def matrixRow (D : Data) (x : ℕ) := every 15 (matrixTest D x)
structure Valid (D : Data) : Prop where
  rows : Holds 0 1716 (rowTest D)
  grams : Holds 0 792 (matrixRow D)

end Prism.Tensor.Pack.Quad
