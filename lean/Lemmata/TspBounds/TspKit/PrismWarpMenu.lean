module

public import Lemmata.TspBounds.TspKit.PrismMenu
public import Lemmata.TspBounds.TspKit.PrismMenuTree

@[expose] public section

namespace Lemmata.TspBounds

/-! Particular inputs for the shifted moment on the 8 by 5 grid.
All inequalities on the grid prices are unchanged. -/
namespace Prism.Warp
open TspKit.Directed TspKit.Directed.Form
open Chart (Input Menu)
open Tensor.Pack (A)

def prices : A → ℕ := ![0,514444351556,1179172049031,1812007973265,2609694957215,3353348418753,4189815213059,5828640507723]
def inLog (i : Input) := ((one+(i.y.stretch 8/i.f)).times 1 5).level
def menu : Menu where
  x := prices
  y := Chart.cx
  cost := Chart.bill
  allowance := 686
  goal := 4553000
  internal := inLog
  external := Input.outLog
  fee := Input.cost
  valid := Input.valid

end Prism.Warp
