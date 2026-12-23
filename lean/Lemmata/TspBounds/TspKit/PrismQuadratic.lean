module

public import Lemmata.TspBounds.TspKit.PrismAlignment

@[expose] public section

namespace Lemmata.TspBounds

/-! Integer matrices for the bidegree (5,2) certificate.
Each table entry records a matrix in row-major order. -/
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein FiniteCheck
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Mat := ℕ → ℕ → ℕ
structure Data where
  a : Mat
  b : Mat
  c : Mat
  v : Mat

def Q : ℕ := 2147483648
def S : ℕ := 268435456
def pad : ℕ := 268435456
def center : ℕ := 134217728
def rho : ℕ := 33554432
def tol : ℕ := 68719476736
def reserve : ℕ := 432000
def entry (w i j z : ℕ) :=
  Nat.land (Nat.shiftRight z (Nat.mul 32 (Nat.add (Nat.mul w i) j))) 4294967295

def aa (D : Data) (x y i j : ℕ) := entry 8 i j (D.a x y)
def ab (D : Data) (x y i j : ℕ) := entry 5 i j (D.b x y)
def bb (D : Data) (x y i j : ℕ) := entry 5 i j (D.c x y)

def tA (D : Data) (x y : ℕ) :=
  add 6 fun j =>
    let x' := xe6.lower x j
    add 5 fun k =>
      add 3 fun t => aa D (xe5.lower x' k) (ye3.lower y t)
        (xe6.letter x j) (xe5.letter x' k)
def tB (D : Data) (x y : ℕ) :=
  add 6 fun j => add 3 fun k => ab D (xe6.lower x j) (ye3.lower y k)
    (xe6.letter x j) (ye3.letter y k)
def tC (D : Data) (x y : ℕ) :=
  add 3 fun j =>
    let y' := ye3.lower y j
    add 2 fun k =>
      add 6 fun t => bb D (xe6.lower x t) (ye2.lower y' k)
        (ye3.letter y j) (ye2.letter y' k)
def rebuilt (D : Data) (x y : ℕ) :=
  Nat.add (Nat.add (Nat.mul 2 (tA D x y)) (Nat.mul 20 (tB D x y))) (Nat.mul 5 (tC D x y))
def linear (x y : ℕ) :=
  Nat.add (add 6 fun j => affT (xe6.letter x j))
    (Nat.mul 2 (add 3 fun j => affC (ye3.letter y j)))
def cellTest (D : Data) (x y : ℕ) :=
  Nat.ble (Nat.add (Nat.mul (360*Q) (Nat.add (fee x y) constantTerm)) (720*pad*gamma))
    (Nat.add (Nat.add ((gamma+reserve)*(360*Q)) (Nat.mul (60*Q) (linear x y)))
      (Nat.mul gamma (rebuilt D x y)))
def rowTest (D : Data) (x : ℕ) := every 35 (cellTest D x)

def blockT (D : Data) (x y i j : ℕ) :=
  Nat.mul 2 (add 5 fun k => aa D (xe5.lower x k) y i j)
def blockB (D : Data) (x y i j : ℕ) := Nat.mul 10 (ab D x y i j)
def blockC (D : Data) (x y i j : ℕ) :=
  Nat.mul 5 (add 2 fun t => bb D x (ye2.lower y t) i j)

end Prism.Tensor.Pack.Quad
