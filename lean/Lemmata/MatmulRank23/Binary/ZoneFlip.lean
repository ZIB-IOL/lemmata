module

public import Lemmata.MatmulRank23.Binary.Stage

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    (h : PointCut d a b c u p x k) (hs : Stage k)

theorem projected_add (d a u p) (i j) :
    label (projected d (addAt a i j) u p) i =
      label (projected d a u p) i + label (projected d a u p) j := by
  funext r l
  simp [label,projected,coord,view,mul_add,add_add_add_comm]

theorem projected_other (d a u p) {l i : Fin 22} (h : l ≠ i) (j) :
    label (projected d (addAt a i j) u p) l = label (projected d a u p) l := by
  funext r t
  simp [label,projected,coord,addAt_other h]

include h

theorem PointCut.flipped {i j : Fin 22} {b' c' : Labels}
    (hi : i ∉ zone (projected d a u p) x)
    (he : Oriented d (addAt a i j) b' c') :
    PointCut d (addAt a i j) b' c' u p x k := by
  have hh : zone (projected d a u p) x ⊆ zone (projected d (addAt a i j) u p) x := by
    intro l hl
    have hl' : l ≠ i := fun e => hi (e ▸ hl)
    rwa [mem_zone,projected_other _ _ _ _ hl',← mem_zone]
  exact ⟨he,h.pivot,h.nonzero,h.many.trans (Nat.add_le_add_right (card_le_card hh) _)⟩

include hs

theorem PointCut.same_zone {i j : Fin 22} {b' c' : Labels}
    (hi : i ∉ zone (projected d a u p) x)
    (he : Oriented d (addAt a i j) b' c') :
    zone (projected d a u p) x = zone (projected d (addAt a i j) u p) x := by
  apply eq_of_subset_of_card_le
  · intro l hl
    have hl' : l ≠ i := fun e => hi (e ▸ hl)
    rwa [mem_zone,projected_other _ _ _ _ hl',← mem_zone]
  · have := (h.flipped hi he).size hs
    have := h.size hs
    omega

theorem PointCut.no_twin {i j : Fin 22} (hij : i ≠ j)
    (hi : i ∉ zone (projected d a u p) x) (hc : c i = c j) :
    let m := projected d a u p
    label m i + label m j ≠ 0 ∧ label m i + label m j ≠ x := by
  have he := h.same_zone hs hi (h.scheme.flip hij hc)
  rw [he,mem_zone,projected_add,not_or] at hi
  exact hi

end Lemmata.MatmulRank23.Binary
