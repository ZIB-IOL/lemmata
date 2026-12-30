module

public import Lemmata.MatmulRank23.Binary.GridSplit
public import Lemmata.MatmulRank23.Binary.PointCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}

def gridSet (g : Grid I) := univ.filter (fun i => cell g i ≠ 0)

def gridOn (g : Grid I) (s : Finset I) : Grid s := fun r => onSet (g r) s

def planeOn (b : PlaneRows F₂ I) (s : Finset I) : PlaneRows F₂ s := fun r => onSet (b r) s

omit [DecidableEq I] in
theorem grid_nonzero (g : Grid I) : NonzeroGrid (gridOn g (gridSet g)) :=
  fun i => (mem_filter.mp i.property).2

omit [DecidableEq I] in
theorem Square.gridSet (h : Square g b n q u) :
    let s := Code.gridSet g
    Square (gridOn g s) (planeOn b s) (onSet n s) (onSet q s) u := by
  intro s
  have hz (r i j) (hj : j ∉ s) : g r i j = 0 := by
    have hh : cell g j = 0 := Classical.byContradiction fun hn => hj (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact congrFun (congrFun hh r) i
  constructor
  · intro r t i j p
    simp only [gridOn,planeOn,onSet,Function.comp_apply,restricted_triple (hz _ _)]
    exact h.balanced r t i j p
  · intro r i j p
    exact (restricted_triple (hz _ _) _ _).trans (h.rel r i j p)
  · intro i j p
    exact (restricted_triple (hz _ _) _ _).trans (h.right i j p)

omit [DecidableEq I] in
theorem Square.limit [Fintype A] [Fintype B] (h : Square g b n q u) :
    width (rows n) (Code.gridSet g) + 5 + width (rows q) (Code.gridSet g) ≤ (Code.gridSet g).card := by
  have := h.gridSet.cost (grid_nonzero _)
  rw [rows_onSet,rows_onSet,Fintype.card_coe] at this
  exact this

omit [DecidableEq I] in
theorem Square.puncture_base (_h : Square g b n q u) :
    let s := Code.gridSet g
    puncture (baseCode g b n) s = baseCode (gridOn g s) (planeOn b s) (onSet n s) := by
  intro s
  have he (w : I → F₂) :
      readout (gridOn g s 0) (planeOn b s 0) (restrict F₂ s w) = readout (g 0) (b 0) w := by
    funext i j
    apply restricted_triple _ (b 0 j) w
    intro l hl
    have hh : cell g l = 0 := Classical.byContradiction fun hn => hl (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact congrFun (congrFun hh 0) i
  rw [baseCode,baseCode,rows_onSet]
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨⟨w,hw.1,rfl⟩,LinearMap.mem_ker.mpr ((he w).trans hw.2)⟩
  · rintro w ⟨⟨v,hv,rfl⟩,hw⟩
    exact ⟨v,⟨hv,LinearMap.mem_ker.mpr ((he v).symm.trans hw)⟩,rfl⟩

end Lemmata.MatmulRank23.Binary.Code
