module

public import Lemmata.TspBounds.TspKit.PrismWarpMenu
public import Lemmata.TspBounds.TspKit.PrismDirections
public import Lemmata.TspBounds.TspKit.PrismChartKnots

@[expose] public section

namespace Lemmata.TspBounds

/-! Four additional price estimates use a common set of knots.
The base case also gives a bound without the junction statistic. -/
namespace Prism.Strata
open TspKit.Directed TspKit.Directed.Form
open Chart (Input Menu)
open Tensor.Pack (A C)
open Tensor.Pack.Quad (entry S)
open Tensor.Pack.Quad.Rebate (bottom)

inductive Stage where
  | plain
  | internal
  | lo (j : Bool)
  | hi (j : Bool)
  | marked

namespace Stage

def number : Stage → ℤ
  | .plain => 87
  | .internal => 11013
  | .lo _ => 10247
  | .hi _ => -7236
  | .marked => -1548

def goal : Stage → ℤ
  | .plain => 4554900
  | _ => 4567600

def raw (n : ℤ) (i : A) (j : C) : ℤ :=
  (entry 5 i j (if 0 ≤ n then bottom else Tensor.Pack.Quad.Rebate.top):ℤ) - 268435456
def extra (n : ℤ) (i : A) (j : C) :=
  -(Q * (2000000*n*raw n i j - 268435456*n*n) / 536870912000000000000)
def price (d : Stage) (i : A) (j : C) :=
  Chart.bill i j + extra d.number i j
def xForm (i : Input) := i.y.stretch 2 / i.f
def den (i : Input) := one + (xForm i).times 13 100
def inside (i : Input) := (one-xForm i*xForm i)/(den i*den i)
def projection (i : Input) (j : Bool) := i.bias j*i.bias j
def benefit (i : Input) :=
  let t := xForm i*xForm i
  let w := t*t
  let v := one + (one-t).times 128 1000
  (w*w*v*v).times (-57344) 100000000
def unit (n : ℤ) := wide (Q*n/1000) 1
def fee (i : Input) : Stage → Form
  | .plain => i.cost
  | .internal => i.cost + (unit 405 - inside i).times 85 10000
  | .lo j => i.cost + (unit 290 - projection i j).times 1 100
  | .hi j => i.cost + (projection i j - unit 460).times 54 10000
  | .marked => i.cost + benefit i
def inLog (i : Input) := ((one+(xForm i).stretch 4).times 1 5).level
def valid (i : Input) : Stage → Bool
  | .internal => i.valid && decide (0 < (den i * den i).lo)
  | _ => i.valid

def menu (d : Stage) : Menu where
  x := Warp.prices
  y := Chart.cx
  cost := d.price
  allowance := 686
  goal := d.goal
  internal := inLog
  external := Input.outLog
  fee := fun i => fee i d
  valid := fun i => valid i d

end Stage
end Prism.Strata
