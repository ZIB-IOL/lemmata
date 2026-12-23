module

public import Lemmata.TspBounds.TspKit.VariablePrice

@[expose] public section

namespace Lemmata.TspBounds

/-! Priced switches in the five-row packet. All tolls here are in
thousandths, before the common integer subdivision factor. -/
noncomputable section
namespace Prism
open TspKit
open TspWeighted (Reading)
set_option maxHeartbeats 3000000

def inner (empty : Bool) : Tariff :=
  ⟨3004,892,1233,2231,if empty then 4932 else 4462⟩
def connector : Tariff := ⟨3212,907,1233,2466,4932⟩
def joint : Tariff := ⟨2761,0,1233,1233,4932⟩

def toll (P : Tariff) (t : Bool) (x : Reading) : ℕ :=
  if x.1 ^^ x.2.1 then (if t ^^ x.1 ^^ x.2.2.1 then P.arm else 0)
  else if x.1 then
    (if x.2.2.1 then P.firstHalf + P.secondHalf - P.rail
     else P.arm + P.rail + P.firstHalf - P.secondHalf)
  else if x.2.2.1 then P.arm + P.rail + P.secondHalf - P.firstHalf
  else P.rail + P.repeatFee - P.firstHalf - P.secondHalf

theorem inner_table : ∀ empty t : Bool, (inner empty).Check t (toll (inner empty) t) := by
  decide +kernel

theorem connector_table : ∀ t : Bool, connector.Check t (toll connector t) := by
  decide +kernel

theorem joint_table : joint.Check false (toll joint false) := by decide +kernel

theorem baseline (S : ℕ) (e : Bool) :
    8*(inner e).base S + 2*connector.base S + 5*joint.base S = 144912*S+177044 := by
  simp only [Tariff.base,inner,connector,joint]
  ring

end Prism
