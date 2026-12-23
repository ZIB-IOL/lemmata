module

public import Lemmata.TspBounds.TspKit.PrismChartKnots
public import Lemmata.TspBounds.TspKit.PrismChart

@[expose] public section

namespace Lemmata.TspBounds

/-! A four-point law is offered to the checker at each corner.
There is no correctness requirement on the search for that law. -/
namespace Prism.Chart
open TspKit.Directed
open Tensor.Pack (A C)
abbrev Corner := Bool × Bool
def sign (b : Bool) : ℤ := if b then 1 else -1
def goal : ℤ := 4534800
def spacing : ℤ := 100000000

structure Recipe where
  x : Bool → A
  y : Bool → C
  t : ℤ
  r : ℤ

namespace Recipe
variable (w : Recipe)

def mass (a : Corner) : ℤ :=
  if a.1 then (if a.2 then min w.t w.r else w.t - min w.t w.r)
  else if a.2 then w.r - min w.t w.r else Q - max w.t w.r
def loc (a : Corner) := (w.x a.1,w.y a.2)
def eval (f : A × C → ℤ) :=
  w.mass (false,false)*f (w.loc (false,false)) + w.mass (false,true)*f (w.loc (false,true)) +
  (w.mass (true,false)*f (w.loc (true,false)) + w.mass (true,true)*f (w.loc (true,true)))
def test (T B L : ℤ) : Bool :=
  decide (0 ≤ w.t ∧ w.t ≤ Q ∧ 0 ≤ w.r ∧ w.r ≤ Q ∧
    w.eval (fun v => tx v.1) ≤ T*Q ∧ w.eval (fun v => cx v.2) ≤ B*Q ∧
    (L*Q + w.eval (fun v => bill v.1 v.2))*spacing ≤ -(goal+686)*Q*Q)
end Recipe

def pick {A : Type} (f : A → ℕ) (u : ℤ) (i j : A) : (Bool → A) × ℤ :=
  (fun b => if b then j else i, (u-f i)*Q/((f j:ℤ)-f i))
def picksT (u : ℤ) :=
  if u < tx 1 then pick tx u 0 1 else
  if u < tx 2 then pick tx u 1 2 else
  if u < tx 3 then pick tx u 2 3 else
  if u < tx 4 then pick tx u 3 4 else
  if u < tx 5 then pick tx u 4 5 else
  if u < tx 6 then pick tx u 5 6 else
  if u < tx 7 then pick tx u 6 7 else
  (fun _ => 7,0)
def picksB (u : ℤ) :=
  if u < cx 1 then pick cx u 0 1 else
  if u < cx 2 then pick cx u 1 2 else
  if u < cx 3 then pick cx u 2 3 else
  if u < cx 4 then pick cx u 3 4 else
  (fun _ => 4,0)
def offer (u v : ℤ) : Recipe :=
  let t := picksT u
  let r := picksB v
  ⟨t.1,r.1,t.2,r.2⟩

namespace Input
variable (i : Input)
def test (a : Corner) :=
  let u := sign a.1
  let v := sign a.2
  (offer (i.T u v) (i.B u v)).test (i.T u v) (i.B u v) (i.L u v)
def accepted :=
  i.valid && i.test (false,false) && i.test (false,true) && i.test (true,false) && i.test (true,true)
end Input
end Prism.Chart
