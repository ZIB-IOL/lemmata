module

public import Lemmata.TspBounds.TspKit.PrismMask

@[expose] public section

namespace Lemmata.TspBounds

/-! Large cuts descend to the quotient. A torn packet spends at
least one internal crossing. When contracting to the full packets
we can lose at most three exterior contacts per torn packet. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open Typical (Row Slot Switch Contact Wiring join source names endOf mask border mask_at
  support boundary)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {l n t d K : ℕ} {D : Draw l n} {S : Finset (Row (5*l) n)}

lemma torn_cost (D : Draw l n) (S : Finset (Row (5*l) n)) :
    #(torn S) ≤ support (wire D) S := by
  let B := univ.filter fun p : Local l n => border (wire D) S (inside D p)
  have he : torn S ⊆ B.image Prod.fst := by
    intro i hi
    obtain ⟨hu,hv⟩ := in_torn.mp hi
    obtain ⟨a,ha⟩ := cross (brush S i) hu hv
    exact mem_image.mpr ⟨(i,a),mem_filter.mpr ⟨mem_univ _,by rw [inner_border];exact ha⟩,rfl⟩
  refine ((card_le_card he).trans card_image_le).trans ?_
  exact card_le_card_of_injOn (inside D) (fun _ hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) (inject_inside D).injOn

lemma quotient (D : Draw l n) (S : Finset (Row (5*l) n)) :
    support D.2 (full S) ≤ 4*support (wire D) S := by
  let B := univ.filter fun j : Switch l n => border (wire D) S (outside j)
  let A := Packet.slots Color (torn S)
  have he : boundary D.2 (full S) ⊆ B ∪ A.image (source D.2) := by
    intro j hj
    by_cases h : ∃ b, (contact D.2 j b).1 ∈ torn S
    · obtain ⟨b,hb⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_product.mpr ⟨hb,mem_univ _⟩,contact_source _ _ _⟩)
    push Not at h
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [outer_border,plug_at (h false),plug_at (h true)]
    exact (mem_filter.mp hj).2
  have hb : B.card ≤ support (wire D) S :=
    card_le_card_of_injOn outside (fun _ hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) inject_outside.injOn
  have ha : #(A.image (source D.2)) ≤ 3*#(torn S) :=
    card_image_le.trans_eq (Packet.card_slots (by simp [Color] : Fintype.card Color = 3) _)
  refine ((card_le_card he).trans (card_union_le _ _)).trans ?_
  have := torn_cost D S
  omega

lemma Regular.short (r : Regular D d t K) (hs : 2*S.card ≤ 4*(5*l)*n)
    (hu : support (wire D) S ≤ d) : S.card ≤ 5*(2*t+d) := by
  obtain ⟨ha,hb,hc⟩ := count_rows S
  have ht := (torn_cost D S).trans hu
  have he := (quotient D S).trans (Nat.mul_le_mul_left 4 hu)
  have hf : 2*#(full S) ≤ 4*l*n := by
    rw [show 4*(5*l)*n = 5*(4*l*n) by ring] at hs
    omega
  have hg : ¬2*t ≤ #(full S) := fun h => he.not_gt (r.expand (full S) h hf)
  omega

end Prism
