module

public import Lemmata.TspBounds.TspKit.Bypass

@[expose] public section

namespace Lemmata.TspBounds

/-! A one-switch arc has two short links at its first arm and
a check contact at each end of its second arm. Both junction arms
carry short links. The dual charge on steps is in thousandths. -/
noncomputable section
namespace Typical
open TspKit
open TspWeighted (Reading valid)

def unit : ℕ := 67108864
def inner := unit+1
def half := 1114*unit
def ordinary : Device := ⟨3140,835*unit,false⟩
def junction : Device := ⟨2613,1,true⟩
def base : ℕ := 10457*unit+4*3140
def fixedBase : ℕ := 7454*unit+4*2613

def toll (t : Bool) (x : Reading) : ℕ :=
  if x.1 ^^ x.2.1 then (if t ^^ x.1 ^^ x.2.2.1 then 3140 else 0)
  else if x.1 then (if x.2.2.1 then 2507 else 2861)
  else if x.2.2.1 then 5089 else 1949

def joint (x : Reading) : ℕ :=
  if x.1 ^^ x.2.1 then (if x.1 ^^ x.2.2.1 then 2613 else 0)
  else if x.1 ^^ x.2.2.1 then 2613 else 2228

set_option maxHeartbeats 2000000
theorem ordinary_table (t : Bool) :
    Table inner half ordinary t (fun x => base+unit*toll t x) := by
  revert t
  decide +kernel

theorem junction_table :
    Table inner half junction false (fun x => fixedBase+unit*joint x) := by
  decide +kernel

lemma ordinary_within : Within inner half ordinary := by constructor <;> decide
lemma junction_within : Within inner half junction := by constructor <;> decide

end Typical
