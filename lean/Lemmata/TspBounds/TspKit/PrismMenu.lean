module

public import Lemmata.TspBounds.TspKit.PrismChartTest

@[expose] public section

namespace Lemmata.TspBounds

/-! A parameterized test for four corner laws. The price allowance is
in units of 10⁻⁸. The proof of a menu can be reused for a different
branching tree or a stronger choice of moments. -/
namespace Prism.Chart
open TspKit.Directed
open Tensor.Pack (A C)

structure Menu where
  x : A → ℕ
  y : C → ℕ
  cost : A → C → ℤ
  allowance : ℤ
  goal : ℤ
  internal : Input → Form
  external : Input → Bool → Form
  fee : Input → Form
  valid : Input → Bool

namespace Menu
variable (m : Menu)

def picksT (u : ℤ) :=
  if u < m.x 1 then pick m.x u 0 1 else
  if u < m.x 2 then pick m.x u 1 2 else
  if u < m.x 3 then pick m.x u 2 3 else
  if u < m.x 4 then pick m.x u 3 4 else
  if u < m.x 5 then pick m.x u 4 5 else
  if u < m.x 6 then pick m.x u 5 6 else
  if u < m.x 7 then pick m.x u 6 7 else
  (fun _ => 7,0)
def picksB (u : ℤ) :=
  if u < m.y 1 then pick m.y u 0 1 else
  if u < m.y 2 then pick m.y u 1 2 else
  if u < m.y 3 then pick m.y u 2 3 else
  if u < m.y 4 then pick m.y u 3 4 else
  (fun _ => 4,0)
def offer (u v : ℤ) : Recipe :=
  let t := m.picksT u
  let r := m.picksB v
  ⟨t.1,r.1,t.2,r.2⟩
def test (w : Recipe) (T B L : ℤ) : Bool :=
  decide (0 ≤ w.t ∧ w.t ≤ Q ∧ 0 ≤ w.r ∧ w.r ≤ Q ∧
    w.eval (fun v => m.x v.1) ≤ T*Q ∧ w.eval (fun v => m.y v.2) ≤ B*Q ∧
    (L*Q + w.eval (fun v => m.cost v.1 v.2))*spacing ≤ -(m.goal+m.allowance)*Q*Q)
def T (i : Input) (u v : ℤ) := -(m.internal i).upper u v
def B (i : Input) (u v : ℤ) :=
  -max ((m.external i false).upper u v) ((m.external i true).upper u v)
def L (i : Input) (u v : ℤ) := (m.fee i).upper u v
def proposal (i : Input) (a : Corner) :=
  let u := sign a.1
  let v := sign a.2
  m.test (m.offer (m.T i u v) (m.B i u v)) (m.T i u v) (m.B i u v) (m.L i u v)
def accepted (i : Input) :=
  m.valid i && m.proposal i (false,false) && m.proposal i (false,true) &&
  m.proposal i (true,false) && m.proposal i (true,true)

end Menu
end Prism.Chart
