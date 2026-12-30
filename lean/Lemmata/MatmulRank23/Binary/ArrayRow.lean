module

public import Lemmata.MatmulRank23.Binary.FullRow

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]

omit [Fintype I] in
theorem width_image_eq (m : A → I → F₂) (s : Finset I) (t : Finset s) :
    width (rows (onSet m s)) t = width (rows m) (t.image Subtype.val) := by
  rw [← span_at,← span_at]
  apply congrArg (fun D : Code F₂ A => finrank F₂ D)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j,rfl⟩
    exact row_mem _ (⟨j.val.val,mem_image_of_mem Subtype.val j.property⟩ : t.image Subtype.val)
  · rintro _ ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    exact row_mem _ (⟨l,hl⟩ : t)

theorem row_image (g : Grid I) (d : Axis) :
    (inRow (gridOn g (gridSet g)) d).image Subtype.val = inRow g d := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := in_cells.mp hj
    exact in_cells.mpr this
  · intro hi
    have hh := in_cells.mp hi
    have hm : i ∈ gridSet g := mem_filter.mpr ⟨mem_univ _,flip_ne.mp (mem_filter.mp hh).2.1⟩
    exact mem_image.mpr ⟨⟨i,hm⟩,in_cells.mpr hh,rfl⟩

variable {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.not_split : ¬SplitBy g (rows q) := by
  intro hs
  obtain ⟨i,hi⟩ := h.lit_nonempty
  obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
  have he := h.spread (x := cell g i) (hs (cell g i) _ (row_mem q l))
    (fun j hj => by by_contra hn; exact mem_support.mp hj (by simp only [mask,ite_eq_right hn]))
  exact hl (by simpa [mask] using congrFun he i)

theorem ArrayData.big_row :
    ∃ d, 4 + width (rows q) (inRow g d) ≤ width (rows (inputs b q)) (inRow g d) := by
  have hn : ¬ SplitBy (gridOn g (gridSet g)) (rows (onSet q (gridSet g))) := by
    rw [rows_onSet]
    exact fun hs => h.not_split (lift_split hs (Or.inr fun _ hi _ hw => h.zero_off hi hw))
  obtain ⟨d,hd⟩ := h.toSquare.gridSet.big_row (grid_nonzero _) h.sharp hn
  have he : inputs (planeOn b (gridSet g)) (onSet q (gridSet g)) =
      onSet (inputs b q) (gridSet g) := by funext l; cases l <;> rfl
  rw [he,width_image_eq,width_image_eq,row_image] at hd
  exact ⟨d,hd⟩

end Lemmata.MatmulRank23.Binary.Code
