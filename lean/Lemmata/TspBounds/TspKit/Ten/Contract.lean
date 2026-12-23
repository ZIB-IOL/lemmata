module

public import Lemmata.TspBounds.TspKit.Ten.RimData
public import Lemmata.TspBounds.TspKit.PrismAlignment

@[expose] public section

namespace Lemmata.TspBounds

/-! The 35 columns of a coefficient row fit in one radix word.
The independent checks below use the original deletion maps. -/
namespace Prism.Tensor.Pack.Ten
open TspKit FiniteCheck Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def rim (k a b y : ℕ) :=
  add 3 fun t =>
    let q := ye3.lower y t
    let u := ye3.letter y t
    add 2 fun s =>
      let r := ye2.lower q s
      let v := ye2.letter q s
      add 2 fun l => Nat.mul (ry r l) (entry k l a b u v)

def rimTest (k a b : ℕ) :=
  Nat.beq (rimWord k a b) (add 35 fun j => Nat.shiftLeft (rim k a b j) (Nat.mul 136 j))

def col (a b x : ℕ) := add 5 (fun k => Nat.mul (lx x k) (rimWord k a b))

def row (x : ℕ) :=
  add 6 fun t =>
    let q := xe6.lower x t
    let a := xe6.letter x t
    add 5 fun s => col a (xe5.letter q s) (xe5.lower q s)

def lane (z j : ℕ) := Nat.land (Nat.shiftRight z (Nat.mul 136 j)) (2^136-1)
def multiplier : ℕ := 180 * 1152921504606846976 * 268435456^2
def enoughAt (i z j : ℕ) := Nat.ble (Nat.mul multiplier (fee i j)) (Nat.mul gamma (lane z j))
def enough (i : ℕ) := every 35 (enoughAt i (row i))

end Prism.Tensor.Pack.Ten
