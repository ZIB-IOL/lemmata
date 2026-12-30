module

public import Lemmata.MatmulRank23.Binary.SlotEquality

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    (h : PointCut d a b c u p x k) (hs : Stage k)
    {l : Vec} {r : Axis} {y : Pair} (ha : DyadAxis x l r y)

namespace PointCut
include h hs ha

theorem small :
    let m := projected d a u p
    let g := remGrid m x l r
    let e := remSide m x r y
    ∀ s : Finset ↥((zone m x)ᶜ), (∀ i ∈ s, ∀ j ∈ s, cell g i = cell g j ∧ e i = e j) →
      s.card ≤ 2 := by
  intro m g e s hh
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj⟩ := hn
    let z := zone m x
    let t := s.image Subtype.val
    have hd : Disjoint z t := by
      apply disjoint_left.mpr
      intro i hi hi'
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi'
      exact mem_compl.mp l.property hi
    have hw : width (plane m) (z ∪ t) ≤ 2 := by
      apply plane_width_two (x := x) (y := label m j.val)
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · rcases mem_zone.mp hi with hz|hz
        · exact ⟨0,0,by simpa using hz⟩
        · exact ⟨1,0,by simpa using hz⟩
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        have hx := ha.same (hh v hv j hj).1 (hh v hv j hj).2
        have he (z : Label) (hz : label m v.val + label m j.val = z) :
            label m v.val = z + label m j.val := by rw [← hz,add_assoc,ZModModule.add_self,add_zero]
        rcases hx with hx|hx
        · exact ⟨0,1,by simpa using he 0 hx⟩
        · exact ⟨1,1,by simpa using he x hx⟩
    have hl := h.scheme.two_cost h.pivot (h.scheme.global hs.floor) hw
    rw [card_union_of_disjoint hd,show t.card = s.card from card_image_of_injective _ Subtype.val_injective] at hl
    have he : z.card + k = 8 := h.size hs
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

end PointCut

end Lemmata.MatmulRank23.Binary
