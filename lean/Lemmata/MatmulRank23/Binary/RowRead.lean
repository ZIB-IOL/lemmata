module

public import Lemmata.MatmulRank23.Binary.PrivateRead

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable section

def projectDir (d : Axis) : (Axis → Ext) →ₗ[Ext] (Fin 2 → Axis → Ext) where
  toFun y i j := inc (dir d i) * y j
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

variable {I A : Type} [Fintype I] [Fintype A] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} (h : Square g b n q u) {w : I → Ext} (hw : w ∈ rows (extend ∘ n))

def inRow (g : Grid I) (d : Axis) := cells (transposeGrid g) (dyadRow d)

theorem is_row {x : Cell} {d : Axis} :
    flipCell x ∈ dyadRow d ↔ ∃ j, flipCell x = tile d j := by
  simp only [dyadRow,mem_filter,mem_univ,true_and]
  revert x d
  decide

include h hw

theorem Square.cell_zero {x : Cell} (hx : kind x = .unit)
    (hz : ∀ j ∉ patch g x, w j = 0) : topRead g b w = 0 := by
  have he (r i j) : (extend (g r i) * extend (b 0 j)) ⬝ᵥ w =
      inc (x r i) * (extend (b 0 j) ⬝ᵥ w) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    by_cases hl : l ∈ patch g x
    · have hh : g r i l = x r i := congrFun (congrFun (in_patch.mp hl) r) i
      simp [extend,inc,hh,mul_assoc]
    · simp [hz l hl]
  have hn : x 1 ≠ 0 := by intro hh; simp [kind,hh] at hx
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  funext i j
  have hh := he 1 r j
  rw [h.wide_read hw,ite_eq_right (by decide)] at hh
  have hn' : inc (x 1 r) ≠ 0 := by simpa [inc] using hr
  change (extend (g 0 i) * extend (b 0 j)) ⬝ᵥ w = 0
  rw [he,(mul_eq_zero.mp hh.symm).resolve_left hn',mul_zero]

theorem Square.on_row {d : Axis} (hs : ∀ i ∉ inRow g d, w i = 0) :
    topRead g b w ∈ (pureAxes (wideSpan (inputs b q) (inRow g d))).map (projectDir d) := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (dir_ne d)
  have hl : dir d l = 1 := (bits _).resolve_left hl
  refine ⟨_,h.wide_pure hw hs l,?_⟩
  funext i j
  change inc (dir d i) * ((extend (g 0 l) * extend (b 0 j)) ⬝ᵥ w) =
    (extend (g 0 i) * extend (b 0 j)) ⬝ᵥ w
  rw [dotProduct,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ∈ inRow g d
  · obtain ⟨v,hv⟩ := is_row.mp (in_cells.mp hz : flipCell (cell g z) ∈ dyadRow d)
    have he (i) : g 0 i z = dir d i * dir v 0 := congrFun (congrFun hv i) 0
    simp [extend,inc,he,hl,mul_assoc]
  · simp [hs z hz]

end

end Lemmata.MatmulRank23.Binary.Code
