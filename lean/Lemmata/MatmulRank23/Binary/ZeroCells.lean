module

public import Lemmata.MatmulRank23.Binary.Tiny

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a : PlaneRows F₂ I} {x : Label}
    {l : Vec} {p : Axis} {y : Pair} (h : DyadAxis x l p y)

def remGrid (a : PlaneRows F₂ I) (x : Label) (l : Vec) (p : Axis) :=
  gridOn (grid a l p) (Lemmata.MatmulRank23.Binary.zone a x)ᶜ

def remSide (a : PlaneRows F₂ I) (x : Label) (p : Axis) (y : Pair) :=
  restrict F₂ (Lemmata.MatmulRank23.Binary.zone a x)ᶜ (side a p y)

theorem mem_grid {j} : j ∈ gridSet (remGrid a x l p) ↔ gridMap l p (label a j.val) ≠ 0 :=
  (mem_filter.trans (and_iff_right (mem_univ _)))

include h

theorem DyadAxis.off (j : ↥((Lemmata.MatmulRank23.Binary.zone a x)ᶜ)) (hj : j ∉ gridSet (remGrid a x l p)) :
    remSide a x p y j = 1 := by
  apply (bits _).resolve_left
  intro he
  exact mem_compl.mp j.property ((h.zone j.val).mpr ⟨not_not.mp (mt mem_grid.mpr hj),he⟩)

theorem DyadAxis.off_width (a : PlaneRows F₂ I) :
    let t := (gridSet (remGrid a x l p))ᶜ
    width (plane a) (Lemmata.MatmulRank23.Binary.zone a x ∪ t.image Subtype.val) ≤ 2 := by
  intro t
  apply plane_width_two (x := ![l,0]) (y := ![0,l])
  intro i hi
  have he : gridMap l p (label a i) = 0 := by
    rcases mem_union.mp hi with hi|hi
    · exact ((h.zone i).mp hi).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact not_not.mp (mt mem_grid.mpr (mem_compl.mp hj))
  refine ⟨a 0 p i,a 1 p i,?_⟩
  funext r v
  rw [(grid_zero h.pivot).mp he r v]
  fin_cases r <;> simp [label,mul_comm]

theorem DyadAxis.same {i j : ↥((Lemmata.MatmulRank23.Binary.zone a x)ᶜ)}
    (hg : cell (remGrid a x l p) i = cell (remGrid a x l p) j)
    (he : remSide a x p y i = remSide a x p y j) :
    label a i.val + label a j.val = 0 ∨ label a i.val + label a j.val = x := by
  apply (h.kernel _).mp
  rw [grid_add,side_add]
  exact ⟨by change cell (remGrid a x l p) i + cell (remGrid a x l p) j = 0
            rw [hg,ZModModule.add_self],CharTwo.add_eq_zero.mpr he⟩

end Lemmata.MatmulRank23.Binary.Code
