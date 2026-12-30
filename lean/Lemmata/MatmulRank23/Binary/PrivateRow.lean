module

public import Lemmata.MatmulRank23.Binary.PrivateFour

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable section

def rowPart {I : Type} [Fintype I] (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂)
    (d : Axis) := (pureAxes (wideSpan (inputs b q) (inRow g d))).map (projectDir d)

theorem aligned_row (x y : Cell) (d j : Axis) (he : flipCell x = tile d j)
    (hy : y ≠ 0) (ha : aligned x y) : flipCell y ∈ dyadRow d := by
  have hh : x = flipCell (tile d j) := congrArg flipCell he
  subst x
  rw [is_row]
  revert ha hy j d y
  decide

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} (h : Square g b n q u) {w : I → Ext} (hw : w ∈ rows (extend ∘ n))
variable {t : Ext} (hg : NonzeroGrid g) (ht : Regular t) (hr : GridRigid g b n q t)

include h hg ht hr

theorem GridRigid.into_rows :
    (multSpace (slide g t) (rows (extend ∘ n))).map (topRead g b) ≤
        rowPart g b q 0 ⊔ rowPart g b q 1 ⊔ rowPart g b q 2 := by
  let D := rowPart g b q
  let U := D 0 ⊔ D 1 ⊔ D 2
  have hl (d : Axis) : D d ≤ U := by
    fin_cases d
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  obtain ⟨v,hv,hn⟩ := (hg.covers ht).everywhere
  apply Submodule.map_le_iff_le_comap.mpr
  apply by_pieces
  intro i
  let x := cell g i
  let s := univ.filter (fun j => aligned x (cell g j))
  have hs (j) : j ∈ s ↔ aligned x (cell g j) := by simp [s]
  have hm : crossTest g x t ∈ rows (slide g t) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem _ _)) (Submodule.smul_mem _ _ (row_mem _ _))
  have hp := ratio_cut hv hn hr.1 s
    (fun j hj => ⟨_,hm,mt ((aligned_test x j ht).mp) (mt (hs j).mpr hj),
      fun z hz => (aligned_test x z ht).mpr ((hs z).mp hz)⟩)
  refine ⟨s,(hs _).mpr (aligned_self x),hp.2,?_⟩
  intro a ha hz
  have hw : a ∈ rows (extend ∘ n) := mul_div_le _ _ ha
  change topRead g b a ∈ U
  rcases classify_cell (flip_ne.mpr (hg i)) with hu|⟨d,j,he⟩
  · have hu' := (flip_unit x).mp (in_invertibles.mp hu)
    rw [h.cell_zero hw hu']
    · exact Submodule.zero_mem _
    intro l hl
    exact hz l (fun hh => hl (in_patch.mpr (aligned_unit ((hs l).mp hh) hu' (hg l)).symm))
  · apply hl d
    apply h.on_row hw
    intro l hl
    exact hz l (fun hh => hl (in_cells.mpr (aligned_row x _ _ _ he (hg l) ((hs l).mp hh))))

end

end Lemmata.MatmulRank23.Binary.Code
