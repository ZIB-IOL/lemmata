module

public import Lemmata.MatmulRank23.Binary.PointZone

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}

def activeOn {I : Type} (q : Axis → I → F₂) (o : Finset I) : Finset o :=
  univ.filter (fun j => ∃ l, q l j.val ≠ 0)

structure PointData (m : PlaneRows F₂ (Fin 22)) (q : Axis → Fin 22 → F₂)
    (x : Label) (k : ℕ) : Prop where
  range : k = 1 ∨ k = 2
  nonzero : x ≠ 0
  size : (zone m x).card + k = 8
  dim : width (rows q) (zone m x)ᶜ = k
  support : 3 + 2*k ≤ (activeOn q (zone m x)ᶜ).card
  cell : ∀ (y : Label) (s : Finset ↥((zone m x)ᶜ)),
    (∀ i ∈ s, ∃ t : F₂, label m i.val = t • x + y) → s.card ≤ k + 1

theorem PhysicalBound.activeOn_card {r : ℕ} (h : PhysicalBound b r) (hu : u ≠ 0)
    (o : Positions) : o.card ≤ r + (activeOn (lost d b u) o).card := by
  let s := activeOn (lost d b u) o
  have hh : sᶜ.image Subtype.val ⊆ silent b (rulingSpace d u) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_contra hn
    have hm := mem_compl.mpr hn
    obtain ⟨l,hl⟩ := (ruling_exterior d u b).1 ⟨j.val,hm⟩
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,l,hl⟩)
  have he := (card_le_card hh).trans (h _ ⟨d,u,hu,rfl⟩)
  rw [card_image_of_injective _ Subtype.val_injective] at he
  have := card_compl_add_card s
  rw [Fintype.card_coe] at this
  change _ ≤ r + s.card
  omega

theorem Oriented.cell_size (h : Oriented d a b c) (hp : u p = 1)
    (ha : BlockFloor a 4 13) (he : (zone (projected d a u p) x).card + k = 8) :
    let m := projected d a u p
    ∀ (y : Label) (s : Finset ↥((zone m x)ᶜ)),
      (∀ i ∈ s, ∃ t : F₂, label m i.val = t • x + y) → s.card ≤ k + 1 := by
  intro m y s hs
  let z := zone m x
  let t := s.image Subtype.val
  have hd : Disjoint z t := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj'
    exact mem_compl.mp i.property hj
  have hw : width (plane m) (z ∪ t) ≤ 2 := by
    apply plane_width_two (x := x) (y := y)
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · rcases mem_zone.mp hi with hz|hz
      · exact ⟨0,0,by simpa using hz⟩
      · exact ⟨1,0,by simpa using hz⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨c,hc⟩ := hs j hj
      exact ⟨c,1,by simpa using hc⟩
  have hh := h.two_cost hp ha hw
  rw [card_union_of_disjoint hd,show t.card = s.card from card_image_of_injective _ Subtype.val_injective] at hh
  change z.card + k = 8 at he
  omega

end Lemmata.MatmulRank23.Binary
