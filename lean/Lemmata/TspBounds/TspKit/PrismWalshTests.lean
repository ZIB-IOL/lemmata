module

public import Lemmata.TspBounds.TspKit.PrismCharacterBits
public import Lemmata.TspBounds.TspKit.PrismStore
public import Lemmata.TspBounds.TspKit.FiniteCheck

@[expose] public section

namespace Lemmata.TspBounds

/-! Exact Walsh sums over the mixed subsets of each corner. Every
physical exterior mask contributes. The two tests use integer arithmetic
on the packed table of cheapest representatives. -/
namespace Prism.Strata.Walsh
open Tensor TspKit
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def sub (q k : Word) (j : Fin 6) := !(q j) || k j
def below (q k : Word) :=
  sub q k 0 && sub q k 1 && sub q k 2 && sub q k 3 && sub q k 4 && sub q k 5
def masks (f : Mask → ℕ) :=
  both fun i => both fun j => both fun k => f ![i,j,k]
def total (q : Word) := masks (fun p => Store.sheet q p)
def aggregate (k : Word) :=
  sum6 fun q => bif below q k then total q else 0
def cell (k : Word) (d : Signs) :=
  Nat.land (Nat.shiftRight (aggregate k) (Nat.mul 256 (address d))) (radix-1)
def pair (f : Bool → ℤ) := f true + f false
def sum5 (f : Signs → ℤ) :=
  pair fun i => pair fun j => pair fun k => pair fun l => pair fun m => f ![i,j,k,l,m]
def transform (k : Word) (s : Signs) := sum5 fun d =>
  bif odd s d then -(cell k d:ℤ) else (cell k d:ℤ)
def denomAt (i : Fin 6) (k : Word) (j : Fin 6) : ℕ :=
  if j = i then 100 else if k j then 113 else 100
def denominator (i : Fin 6) (k : Word) :=
  let v := denomAt i k
  v 0*v 1*v 2*v 3*v 4*v 5
def corner (i : Fin 6) (s : Signs) (h : Word) : Word :=
  fun j => if cross j s then false else if i = j then true else h j

def den (i : Fin 6) (k : Word) : ℤ :=
  32*(units:ℤ)*100000000*denominator i k
def testD (i : Fin 6) (s : Signs) (h : Word) :=
  let k := corner i s h
  let c := transform k s
  let z := transform k zero
  let r := den i k * ((upper i s:ℤ)-1)
  (cross i s) || decide ((100000000*c+z)*10^18 ≤ r ∧ (-100000000*c+z)*10^18 ≤ r)
def testA (i : Fin 6) (j : Bool) (h : Word) :=
  let s := endpoint i j
  let k := corner i s h
  decide (den i k * (lower i j:ℤ) ≤
    (100000000*transform k s-transform k zero)*10^18)

def andTwo (f : Bool → Bool) := f true && f false
def everySigns (f : Signs → Bool) :=
  andTwo fun i => andTwo fun j => andTwo fun k => andTwo fun l => andTwo fun m =>
    f ![i,j,k,l,m]
def everyWord (f : Word → Bool) :=
  andTwo fun a => andTwo fun i => andTwo fun j => andTwo fun k => andTwo fun l => andTwo fun m =>
    f ![a,i,j,k,l,m]
def accept (i : Fin 6) :=
  everySigns (fun s => everyWord (testD i s)) && andTwo (fun j => everyWord (testA i j))

end Prism.Strata.Walsh
