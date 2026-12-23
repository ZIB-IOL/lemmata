module

public import Lemmata.TspBounds.TspKit.Directed

@[expose] public section

namespace Lemmata.TspBounds

/-! Evaluation of a single normalized label on a rectangle, including
the branches where a conditional letter has zero probability. -/
namespace Prism.Chart
open TspKit.Directed TspKit.Directed.Form
def sigma := wide 177135636420 8
def alpha := wide 929662996654 8
def kappa := wide 526646199598 8
def zeta := wide 236211705339 8
def rate := wide (Q*67/1000) 1

def conditional (p g : Form) :=
  if p.lo ≤ 0 then half else
  let t := g.magnitude / p
  if t.lo < -Q ∨ 2*Q < t.hi then half else t

def common (p g : Form) :=
  let t := conditional p g
  p + (-g).positive.times 67 1000 + g.magnitude*t*(rate + t.times 1 3)

def adjust (p g : Form) (b : Bool) :=
  let r := g.positive
  if b then common p g + (r.times 67 1000 - p.times 172 100000).positive
  else common p g + (r.times 8 1000 + (p.times 86 100000 - r.times 72 1000).positive)

structure Input where
  x : Form
  h : Form

namespace Input
variable (i : Input)

def xx := i.x*i.x
def d := one + alpha*i.xx
def y := i.x*(alpha+i.xx)/i.d
def yy := i.y*i.y
def W := one + (alpha*i.xx).stretch 2 + i.xx*i.xx
def f := one + i.yy
def U := one + sigma*i.yy
def V := sigma + i.yy
def w := kappa*i.y
def p := one+i.h
def q := one-i.h
def det := i.U*i.V - i.w*i.w
def den := i.V*i.p*i.p + i.U*i.q*i.q - (i.w*i.p*i.q).stretch 2
def cap := i.det.stretch 4 / i.den
def factor := zeta*i.y / i.det
def g := i.factor * (i.U*i.q - i.w*i.p)
def b := i.factor * (i.V*i.p - i.w*i.q)
def P := adjust i.p i.g
def H := adjust i.q i.b
def total (j : Bool) := i.P j + i.H j
def charge (j : Bool) := (i.total j).times 1 2
def bias (j : Bool) := (i.P j - i.H j)/i.total j
def cost := i.d.lg.stretch 2 - i.W.lg.times 3 2 + i.f.lg.times 4 5 +
  i.cap.lg.times 1 5 + (i.charge false).lg.times 4 15 + (i.charge true).lg.times 2 15
def inLog := (i.y.stretch 2/i.f).level
def outLog (j : Bool) := (one - i.bias j * i.bias j).level

def valid : Bool :=
  decide (0 < i.d.lo ∧ 0 < i.W.lo ∧ 0 < i.f.lo ∧ 0 < i.det.lo ∧ 0 < i.den.lo ∧
    0 < i.cap.lo ∧ 0 < (i.total false).lo ∧ 0 < (i.total true).lo ∧
    0 < (i.charge false).lo ∧ 0 < (i.charge true).lo)

def T (u v : ℤ) := -i.inLog.upper u v
def B (u v : ℤ) := -max ((i.outLog false).upper u v) ((i.outLog true).upper u v)
def L (u v : ℤ) := i.cost.upper u v

end Input
end Prism.Chart
