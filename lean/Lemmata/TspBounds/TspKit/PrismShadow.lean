module

public import Lemmata.TspBounds.TspKit.PrismDeviation
public import Lemmata.TspBounds.TspKit.PrismShortGain
public import Lemmata.TspBounds.TspKit.PrismMarginal

@[expose] public section

namespace Lemmata.TspBounds

/-! Extend the marks to arbitrary exterior words using the local sign
product. The extension agrees exactly with the public marks on emitted
words. This allows independent summation over all exterior words. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount LocalTest Real
open Typical (Row Switch Twists Route Shorts Longs Bits Node Arc Seat pass decode lift halfspin)
open Weave (Color Name name_card)
open scoped BigOperators Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}

def inferred (D : Draw l n) (y : Twists (5*l) n) (v : Words l n) (i : Row l n) :=
  stamp ((splitTwist D y).1 i) (splitWord D v i)

namespace Plan
variable (p : Plan)

def imprint (D : Draw l n) (y : Twists (5*l) n) (z : Kinds l n) (v : Words l n) (j : Local l n) :=
  p.mark j.2 (Scalar.label ∘ leftAt D z j.1) (Scalar.label ∘ rightAt D z j.1) (inferred D y v j.1)

def shadow (D : Draw l n) (y : Twists (5*l) n) (z : Kinds l n) (v : Words l n) :
    Link.Marks (5*l) n :=
  Sum.elim (p.imprint D y z v) (fun _ => 0) ∘ (places D).symm

lemma inner_shadow (D : Draw l n) (y z v j) :
    p.shadow D y z v (inside D j) = p.imprint D y z v j := by
  change p.shadow D y z v (places D (.inl j)) = _
  rw [shadow,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

lemma outer_shadow (D : Draw l n) (y z v j) : p.shadow D y z v (outside j) = 0 := by
  change p.shadow D y z v (places D (.inr j)) = _
  rw [shadow,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

lemma shadow_abs (D : Draw l n) (y z v j) : |p.shadow D y z v j| ≤ 1 := by
  obtain ⟨j,rfl⟩ := (places D).surjective j
  cases j
  · rw [show places D (.inl _) = inside D _ from rfl,inner_shadow]
    exact p.mark_abs _ _ _ _
  · rw [show places D (.inr _) = outside _ from rfl,outer_shadow]
    simp

lemma shadow_zero (D : Draw l n) (y) (z : Kinds l n) (v) (j : Switch (5*l) n)
    (h : (z j.1).x = 0) : p.shadow D y z v j = 0 := by
  obtain ⟨j,rfl⟩ := (places D).surjective j
  cases j with
  | inl a =>
    rw [show places D (.inl a) = inside D a from rfl,inner_shadow,imprint,mark,
      (p.empty _ h).1,zero_mul]
  | inr b => exact p.outer_shadow D y z v b

lemma shadow_emitted (D : Draw l n) (y z) (u : Longs (5*l) n) :
    p.shadow D y z (emitted D y u) = p.field D y z := by
  have he : inferred D y (emitted D y u) = signals D y := funext (stamp_at D y u)
  unfold shadow imprint
  rw [he]
  rfl

end Plan
end Prism.Strata
