module

public import Lemmata.TspBounds.TspKit.Ten.Data
public import Lemmata.TspBounds.TspKit.PrismStrataMenu

@[expose] public section

namespace Lemmata.TspBounds

/-! All prices use the same moment constraints. A corner is tested with
one recipe and four bills, including the larger charge of each bias pair. -/
namespace Prism.Strata.Shared
open TspKit.Directed
open Tensor.Pack.Ten
open Chart (Input Menu Recipe Corner sign spacing)

def index : Stage → ℕ
  | .internal => 0
  | .lo _ => 1
  | .hi _ => 2
  | .marked => 3
  | .plain => 0

def menu (d : Stage) : Menu where
  x := Warp.prices
  y := Chart.cx
  cost := fun a b => billAt (index d) a.val b.val
  allowance := 15
  goal := 4567600
  internal := Stage.inLog
  external := Input.outLog
  fee := fun i => Stage.fee i d
  valid := fun i => Stage.valid i d

def rent (w : Recipe) (n : ℕ) := w.eval fun v => billAt n v.1.val v.2.val
def pays (w : Recipe) (n : ℕ) (g : ℤ) :=
  decide ((g * Q + rent w n)*spacing ≤ -(4567600+15)*Q*Q)
def shared (w : Recipe) (t b : ℤ) :=
  decide (0 ≤ w.t ∧ w.t ≤ Q ∧ 0 ≤ w.r ∧ w.r ≤ Q ∧
    w.eval (fun v => Warp.prices v.1) ≤ t*Q ∧ w.eval (fun v => Chart.cx v.2) ≤ b*Q)
def check (i : Input) (u v : ℤ) :=
  let t := (menu .internal).T i u v
  let b := (menu .internal).B i u v
  let w := (menu .internal).offer t b
  let g (d : Stage) := (Stage.fee i d).upper u v
  shared w t b && pays w 0 (g .internal) &&
    pays w 1 (max (g (.lo false)) (g (.lo true))) &&
    pays w 2 (max (g (.hi false)) (g (.hi true))) && pays w 3 (g .marked)

def accept (i : Input) :=
  Stage.valid i .internal && check i (-1) (-1) && check i (-1) 1 &&
    check i 1 (-1) && check i 1 1

end Prism.Strata.Shared
