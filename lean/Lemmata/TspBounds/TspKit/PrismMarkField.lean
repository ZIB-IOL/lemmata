module

public import Lemmata.TspBounds.TspKit.PrismRouteBatch
public import Lemmata.TspBounds.TspKit.PrismPacketLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! Assign the publicly determined mark to its actual ordinary switch.
The two pins of a switch use the same mark. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount Real
open Typical (Arc Switch Row Route Twists)
open Weave (Name name_card)
open Link (Grid bin Marks)
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {l n : ℕ}

def places (D : Draw l n) : Local l n ⊕ Switch l n ≃ Switch (5*l) n :=
  (Equiv.sumCongr D.1 (Equiv.refl _)).trans (merge l n)

namespace Plan
variable (p : Plan)
def assigned (D : Draw l n) (y : Twists (5*l) n) (z : Kinds l n) (j : Local l n) :=
  p.mark j.2 (Scalar.label ∘ leftAt D z j.1) (Scalar.label ∘ rightAt D z j.1) (signals D y j.1)
def field (D : Draw l n) (y : Twists (5*l) n) (z : Kinds l n) : Marks (5*l) n :=
  Sum.elim (p.assigned D y z) (fun _ => 0) ∘ (places D).symm

lemma inner_field (D : Draw l n) (y z j) :
    p.field D y z (inside D j) = p.assigned D y z j := by
  change p.field D y z (places D (.inl j)) = _
  rw [field,Function.comp_apply,Equiv.symm_apply_apply]
  rfl
lemma outer_field (D : Draw l n) (y z j) : p.field D y z (outside j) = 0 := by
  change p.field D y z (places D (.inr j)) = _
  rw [field,Function.comp_apply,Equiv.symm_apply_apply]
  rfl
lemma field_abs (D : Draw l n) (y z j) : |p.field D y z j| ≤ 1 := by
  obtain ⟨j,rfl⟩ := (places D).surjective j
  cases j
  · rw [show places D (.inl _) = inside D _ from rfl,inner_field]
    exact p.mark_abs _ _ _ _
  · rw [show places D (.inr _) = outside _ from rfl,outer_field]
    simp

lemma inner_name (D : Draw l n) (j : Local l n) : (inside D j).1 = (D.1 j).1 := rfl
lemma outer_name (j : Switch l n) : (outside j).1 = j.1 := rfl

theorem distribute_marks (D : Draw l n) (y z) (F : Switch (5*l) n → ℝ → ℝ) :
    ∑ i, F i (p.field D y z i) =
      (∑ i, ∑ j, F (inside D (i,j)) (p.assigned D y z (i,j))) +
      ∑ i, ∑ j, F (outside (i,j)) 0 := by
  rw [← Equiv.sum_comp (places D),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [field,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

end Plan
end Prism.Strata
