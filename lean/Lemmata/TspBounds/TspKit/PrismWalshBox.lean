module

public import Lemmata.TspBounds.TspKit.PrismWalshData

@[expose] public section

namespace Lemmata.TspBounds

/-! Cauchy's lower bound for the mean squared predictor. Each repeated
slot is paid once, since every nonzero power is even. -/
noncomputable section
namespace Prism.Strata.Walsh.Polynomial
open TspKit.Homogeneous Box
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def sumTwo (f : Bool → Box) := f true + f false
def sumSigns (f : Signs → Box) :=
  sumTwo fun a => sumTwo fun b => sumTwo fun c => sumTwo fun d => sumTwo fun e =>
    f ![a,b,c,d,e]
def sumEdges (f : Fin 6 → Box) := f 0+f 1+f 2+f 3+f 4+f 5

def side (u v : Box) (b : Bool) := if b then 290*v+460*u else 1000*(u+v)
def plain (b : Bool) := if b then 405*xc+1000*x else 1000*(x+xc)
def item (i : Fin 6) (f : Role → Bool) (j : Fin 6) :=
  if i = j then (1:Box) else plain (f (.inl j))
def monomial (i : Fin 6) (f : Role → Bool) :=
  let p := item i f
  p 0*p 1*p 2*p 3*p 4*p 5 * side y yc (f (.inr 0)) * side y yc (f (.inr 1)) *
    side z zc (f (.inr 2))
def first :=
  sumEdges fun i => sumTwo fun j => num (lower i j)*monomial i (active (endpoint i j))
def cost (i : Fin 6) (j : Bool) (s : Signs) :=
  num (upper i s ^ 2)*monomial i (join s (endpoint i j)) +
  num (upper i s * upper i (partner i s))*monomial i (triple i s (endpoint i j))
def second := sumEdges fun i => sumTwo fun j => sumSigns (cost i j)
def left := 12 * monomial 0 (fun _ => false) * second
def right := 25 * first^2

set_option maxHeartbeats 0 in
theorem checked : Formula.test left.high right.low = true := by decide +kernel

theorem ordered {w} (h : UnitBox w) : left.val w ≤ right.val w := Box.le checked h

end Prism.Strata.Walsh.Polynomial
