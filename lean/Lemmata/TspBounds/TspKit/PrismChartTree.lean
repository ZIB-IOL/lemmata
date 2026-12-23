module

public import Lemmata.TspBounds.TspKit.PrismChartTest

@[expose] public section

namespace Lemmata.TspBounds

/-! A dyadic rectangle can be checked directly or split into two
halves. The evenness test makes bisection exact. -/
namespace Prism.Chart
open TspKit.Directed

structure Rect where
  x : ℤ
  h : ℤ
  u : ℤ
  v : ℤ

def root : Rect := ⟨Q/2,0,Q/2,Q⟩
def Rect.input (r : Rect) : Input := ⟨⟨r.x,r.u,0,0⟩,⟨r.h,0,r.v,0⟩⟩
def Rect.can (r : Rect) (d : Bool) : Bool :=
  if d then decide (2*(r.u/2) = r.u) else decide (2*(r.v/2) = r.v)
def Rect.child (r : Rect) (d b : Bool) : Rect :=
  if d then ⟨r.x+sign b*(r.u/2),r.h,r.u/2,r.v⟩
  else ⟨r.x,r.h+sign b*(r.v/2),r.u,r.v/2⟩

inductive Shape where
  | tip
  | fork (l r : Shape)

def Shape.check (r : Rect) (d : Bool) : Shape → Bool
  | .tip => r.input.accepted
  | .fork a b => r.can d && a.check (r.child d false) (!d) && b.check (r.child d true) (!d)

inductive Verified : Rect → Prop where
  | block (r : Rect) (d : Bool) (a : Shape) (h : a.check r d = true) : Verified r
  | join (r : Rect) (d : Bool) (h : r.can d = true) (l : Verified (r.child d false))
      (s : Verified (r.child d true)) : Verified r

end Prism.Chart
