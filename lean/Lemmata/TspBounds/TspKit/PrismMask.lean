module

public import Lemmata.TspBounds.TspKit.PrismExpose

@[expose] public section

namespace Lemmata.TspBounds

/-! Restrict a cut of the full row graph to individual packets. Track
the marks at both types of switches, including loops at the boundary. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open Typical (Row Slot Switch Contact Wiring join source names endOf mask border mask_at
  support boundary)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {l n : ℕ}

def brush (S : Finset (Row (5*l) n)) (i : Row l n) (r : Fin 5) : Bool :=
  decide (row l n (i,r) ∈ S)
def touched (S : Finset (Row (5*l) n)) :=
  S.image fun j => ((row l n).symm j).1
def full (S : Finset (Row (5*l) n)) :=
  univ.filter (fun i => ∀ r, brush S i r)
def torn (S : Finset (Row (5*l) n)) := touched S \ full S
def plug (S : Finset (Row (5*l) n)) (z : Slot l n) :=
  brush S z.1 (outlet z.2)
def contact (w : Wiring l n) (j : Switch l n) (b : Bool) :=
  w.symm (join l n (j,b))

lemma in_touched {S : Finset (Row (5*l) n)} {i} :
    i ∈ touched S ↔ ∃ r, brush S i r := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨((row l n).symm j).2,by simp [brush,hj]⟩
  rintro ⟨r,hr⟩
  exact mem_image.mpr ⟨row l n (i,r),of_decide_eq_true hr,by simp⟩

lemma in_full {S : Finset (Row (5*l) n)} {i} :
    i ∈ full S ↔ ∀ r, brush S i r := by simp [full]

lemma in_torn {S : Finset (Row (5*l) n)} {i} :
    i ∈ torn S ↔ (∃ r, brush S i r) ∧ (∃ r, ¬ brush S i r) := by
  rw [torn,mem_sdiff,in_touched,in_full,not_forall]

lemma plug_at {S : Finset (Row (5*l) n)} {z : Slot l n} (h : z.1 ∉ torn S) :
    plug S z = decide (z.1 ∈ full S) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,in_full]
  exact ⟨fun hz r => by
    by_contra hb
    exact h (in_torn.mpr ⟨⟨_,hz⟩,r,hb⟩),fun hz => hz _⟩

lemma count_rows (S : Finset (Row (5*l) n)) :
    5*#(full S) ≤ S.card ∧ S.card ≤ 5*#(touched S) ∧
    #(touched S) = #(torn S) + #(full S) := by
  have hh : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  refine ⟨?_,?_,?_⟩
  · rw [← Packet.card_slots hh]
    exact card_le_card_of_injOn (row l n)
      (fun z hz => of_decide_eq_true (in_full.mp (mem_product.mp hz).1 z.2)) (row l n).injective.injOn
  · rw [← Packet.card_slots hh]
    exact card_le_card_of_injOn (row l n).symm (fun j hj =>
      mem_product.mpr ⟨mem_image_of_mem _ hj,mem_univ _⟩) (row l n).symm.injective.injOn
  have hs : full S ⊆ touched S :=
    fun i hi => in_touched.mpr ⟨0,in_full.mp hi 0⟩
  rw [torn,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]

lemma inner_mask (D : Draw l n) (S : Finset (Row (5*l) n)) (p : Local l n) (b : Bool) :
    mask (wire D) S (inside D p,b) = brush S p.1 (leg p.2 b) := by
  rw [mask_at,inner_slot D p b]
  rfl

lemma outer_mask (D : Draw l n) (S : Finset (Row (5*l) n)) (j : Switch l n) (b : Bool) :
    mask (wire D) S (outside j,b) = plug S (contact D.2 j b) := by
  rw [mask_at,outer_slot]
  rfl

lemma inner_border (D : Draw l n) (S : Finset (Row (5*l) n)) (p : Local l n) :
    border (wire D) S (inside D p) = active (brush S p.1) (.inl p.2) := by
  rw [border,Cut.split,inner_mask,inner_mask]
  rfl

lemma outer_border (D : Draw l n) (S : Finset (Row (5*l) n)) (j : Switch l n) :
    border (wire D) S (outside j) = (plug S (contact D.2 j false) ^^ plug S (contact D.2 j true)) := by
  rw [border,Cut.split,outer_mask,outer_mask]

lemma contact_source (w : Wiring l n) (j : Switch l n) (b : Bool) :
    source w (contact w j b) = j := by simp [contact,source,join]

end Prism
