module

public import Lemmata.TspBounds.TspKit.PrismLocal

@[expose] public section

namespace Lemmata.TspBounds

/-! Resolve a global reading into internal pairs and an exterior
word on each list. The short readings, twists and exterior words
each have an exact change of coordinates. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open Typical (Row Slot Switch Contact Wiring Twists Route Short Shorts Longs pass decode
  Bits Node panel align index lift Arc Seat)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
variable {l n : ℕ}

abbrev Blocks (l n : ℕ) (A : Type) := Row l n → Core A
abbrev Ends (l n : ℕ) (A : Type) := Name n → Arc l → A
abbrev Words (l n : ℕ) := Name n → Seat l → Letter
abbrev Kinds (l n : ℕ) := Data (Kind l) n

def regroup (D : Draw l n) : Local l n ⊕ Switch l n ≃ Switch (5*l) n :=
  (Equiv.sumCongr D.1 (Equiv.refl _)).trans (merge l n)

def unzip (D : Draw l n) (A : Type) :
    (Switch (5*l) n → A) ≃ Blocks l n A × Ends l n A :=
  ((Equiv.arrowCongr (regroup D).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.curry _ _ _))

def splitShort (D : Draw l n) : Shorts (5*l) n ≃ Blocks l n Bits × Ends l n Bits :=
  ((Equiv.piCongrRight (fun _ => Typical.pack (5*l))).trans (Equiv.curry _ _ _).symm).trans
    (unzip D Bits)

def splitLong (D : Draw l n) : Longs (5*l) n ≃ Blocks l n Bits × Ends l n Bits :=
  (Equiv.curry _ _ _).symm.trans (unzip D Bits)

def splitTwist (D : Draw l n) : Twists (5*l) n ≃ Blocks l n Bool × Ends l n Bool :=
  unzip D Bool

def splitWord (D : Draw l n) : Words l n ≃ (Row l n → Face) :=
  ((Equiv.curry _ _ _).symm.trans
    (Equiv.arrowCongr D.2.symm (Equiv.refl _))).trans (Equiv.curry _ _ _)

def letters (t : Ends l n Bool) (p : Ends l n Bits) : Words l n :=
  fun i j => emit (t i j.1) (Typical.value (p i j.1) j.2) j.2

def emitted (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n) : Words l n :=
  letters (splitTwist D y).2 (splitLong D p).2

def kindOf (x : Shorts (5*l) n) (v : Words l n) : Kinds l n :=
  fun i => (level (x i),Histogram.idx (v i))

lemma prod_switch (D : Draw l n) (F : Switch (5*l) n → ℝ) :
    (∏ j, F j) =
    (∏ i : Row l n, ∏ a : Fin 6, F (inside D (i,a))) *
    (∏ v : Name n, ∏ b : Arc l, F (outside (v,b))) := by
  rw [← Equiv.prod_comp (regroup D),Fintype.prod_sum_type,
    Fintype.prod_prod_type,Fintype.prod_prod_type (α₁ := Name n)]
  rfl

lemma prod_contact (D : Draw l n) (F : Contact l n → ℝ) :
    (∏ v : Name n, ∏ b : Seat l, F (v,b)) =
    (∏ i : Row l n, ∏ a : Color, F (D.2 (i,a))) := by
  rw [← Fintype.prod_prod_type F,← Equiv.prod_comp D.2,Fintype.prod_prod_type]

lemma word_slot (D : Draw l n) (v : Words l n) (i : Row l n) (c : Color) :
    splitWord D v i c = v (D.2 (i,c)).1 (D.2 (i,c)).2 := rfl

lemma pin_of (i : Row l n) (r : Fin 5) (c : Color) :
    pin l n (i,seat.symm (r,c)) = (row l n (i,r),c) := by
  change (row l n (i,(seat (seat.symm (r,c))).1),(seat (seat.symm (r,c))).2) = _
  rw [Equiv.apply_symm_apply]

end Prism
