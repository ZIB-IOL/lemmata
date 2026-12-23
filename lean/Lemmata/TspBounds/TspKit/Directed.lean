module

public import Lemmata.TspBounds.TspKit.PacketTangent

@[expose] public section

namespace Lemmata.TspBounds

/-! Integer affine enclosures in two variables, with a common binary
scale. The predicates validating division and logarithms are separate
from the evaluator. -/
namespace TspKit.Directed
open PacketLog

def Q : ℤ := 4398046511104
def billion : ℤ := 1000000000

def mant (m : ℕ) := 128*m / 2^m.log2
def shift (m : ℕ) := mant m * 2^m.log2
def coarse (m : ℕ) : ℤ :=
  (height (mant m - 128):ℤ) + (m.log2 - (42:ℤ))*693147180
def cubic (n d : ℤ) := Q*(6*n*d*d - 3*n*n*d + 2*n^3) / (6*d^3)
def center (m : ℕ) :=
  coarse m * Q / billion + cubic (128*m - (shift m:ℤ)) (shift m)
def slack (m : ℕ) := (m.log2 + (50:ℤ))*Q/billion + 4

structure Form where
  c : ℤ
  x : ℤ
  y : ℤ
  e : ℤ

namespace Form

def wide (c e : ℤ) : Form := ⟨c,0,0,e⟩
def one := wide Q 0
def zero := wide 0 0
def half := wide (Q / 2) (Q / 2)
def R (f : Form) := f.e + |f.x| + |f.y|
def lo (f : Form) := f.c - f.R
def hi (f : Form) := f.c + f.R
def upper (f : Form) (u v : ℤ) := f.c + f.x*u + f.y*v + f.e
def shrink (f : Form) (d : ℤ) : Form :=
  ⟨f.c/d, f.x/d, f.y/d, f.e/d+4⟩
def plus (f g : Form) : Form :=
  ⟨f.c+g.c, f.x+g.x, f.y+g.y, f.e+g.e⟩
def opp (f : Form) : Form := ⟨-f.c,-f.x,-f.y,f.e⟩
instance : Add Form := ⟨plus⟩
instance : Neg Form := ⟨opp⟩
instance : Sub Form := ⟨fun f g => f + -g⟩
def stretch (f : Form) (n : ℤ) : Form := ⟨n*f.c,n*f.x,n*f.y,|n| * f.e⟩
def times (f : Form) (n b : ℤ) := (f.stretch n).shrink b
def prod (f g : Form) : Form :=
  ⟨f.c*g.c, f.x*g.c+f.c*g.x, f.y*g.c+f.c*g.y,
    |f.c| * g.e+|g.c| * f.e+f.R*g.R⟩
def mul (f g : Form) := (f.prod g).shrink Q
instance : Mul Form := ⟨mul⟩

def recNumer (f : Form) : Form :=
  ⟨Q*Q*f.c*f.lo,-Q*Q*f.x*f.lo,-Q*Q*f.y*f.lo,Q*Q*(f.e*f.lo+f.R*f.R)⟩
def inv (f : Form) := f.recNumer.shrink (f.c*f.c*f.lo)
instance : Div Form := ⟨fun f g => f * g.inv⟩

def logAt (m : ℕ) := wide (center m) (slack m)
def logNumer (f : Form) : Form :=
  ⟨0,Q*f.x*f.lo,Q*f.y*f.lo,Q*(f.e*f.lo+f.R*f.R)⟩
def lg (f : Form) := logAt f.c.toNat + f.logNumer.shrink (f.c*f.lo)

def span (n : ℤ) := wide (n/2) (n/2+1)
def positive (f : Form) :=
  if 0 ≤ f.lo then f else if f.hi ≤ 0 then zero else span f.hi
def magnitude (f : Form) :=
  if 0 ≤ f.lo then f else if f.hi ≤ 0 then -f else span (|f.c|+f.R)
def level (f : Form) :=
  if Q ≤ f.hi then zero else
  if f.c ≤ f.R*4 then
    let m := (max 1 f.hi).toNat
    wide (min 0 (center m + slack m)) 0
  else
    let g := f.lg
    if 0 < g.hi then zero else g

end Form
end TspKit.Directed
