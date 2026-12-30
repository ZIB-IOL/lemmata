module

public import Lemmata.MatmulRank23.Binary.ZeroCells

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    (h : PointCut d a b c u p x k) (hs : Stage k)
    {l : Vec} {r : Axis} {y : Pair} (ha : DyadAxis x l r y)

namespace PointCut
include h hs ha

theorem zeros :
    (gridSet (remGrid (projected d a u p) x l r))ᶜ.card ≤ 2 := by
  let m := projected d a u p
  let z := zone m x
  let t := (gridSet (remGrid m x l r))ᶜ
  have hh := h.scheme.two_cost h.pivot (h.scheme.global hs.floor) (ha.off_width m)
  have hd : Disjoint z (t.image Subtype.val) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    exact mem_compl.mp j.property hi
  rw [card_union_of_disjoint hd,card_image_of_injective _ Subtype.val_injective] at hh
  have he : z.card + k = 8 := h.size hs
  change t.card ≤ 2
  omega

theorem distinct :
    let m := projected d a u p
    DistinctOn (onSet (table d c) (zone m x)ᶜ) (gridSet (remGrid m x l r))ᶜ := by
  intro m i hi j hj he
  by_contra hn
  have hc : c i.val = c j.val := by
    funext l
    obtain ⟨v,rfl⟩ := (axes d).surjective l
    exact he v
  have ht := h.no_twin hs (mt Subtype.ext hn) (mem_compl.mp i.property) hc
  have heq : cell (remGrid m x l r) i = cell (remGrid m x l r) j := by
    simp [gridSet] at hi hj
    exact hi.trans hj.symm
  exact (ha.same heq ((ha.off _ (mem_compl.mp hi)).trans (ha.off _ (mem_compl.mp hj)).symm)).elim ht.1 ht.2

theorem lifted :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    Lifted (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet (table d c) o)
      (onSet (lost d b u) o) (dropIndex r) (remSide m x r y) := by
  intro m o
  have hv := h.scheme.slice h.pivot
  have he : Covers (onSet (table d c) o) := by
    intro i
    obtain ⟨v,hv⟩ := Function.ne_iff.mp (h.scheme.cycle.nonzero i.val)
    obtain ⟨w,rfl⟩ := (axes d).surjective v
    exact ⟨w,hv⟩
  refine ⟨hv.square (ha.narrow m),?_,side_width he (h.distinct hs ha) (h.zeros hs ha)
    (ha.off) (hv.side_orth ha),ha.off,hv.side_orth ha⟩
  have hh : finrank F₂ (rows (onSet (table d c) o)) = 9 := by
    rw [rows_onSet]
    exact hv.zone_dim x
  rw [hh,(h.data hs).length]

end PointCut

end Lemmata.MatmulRank23.Binary
