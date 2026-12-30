module

public import Lemmata.MatmulRank23.Binary.Slice

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I A k : Type} [Field k] [Fintype A]

theorem rows_card (n : A → I → k) : finrank k (rows n) ≤ Fintype.card A := by
  let m := Matrix.of (fun i j => n j i)
  exact (m.rank_eq_finrank_span_cols.symm.le.trans m.rank_le_card_width)

theorem rows_flip [Fintype I] (n : A → I → k) :
    finrank k (rows n) = finrank k (rows fun i j => n j i) := by
  let m := Matrix.of (fun i j => n j i)
  exact m.rank_eq_finrank_span_cols.symm.trans
    ((m.rank_transpose.symm).trans m.transpose.rank_eq_finrank_span_cols)

theorem width_by_columns (n : A → I → k) (s : Finset I) {D : Code k A}
    (h : ∀ i ∈ s, (fun j => n j i) ∈ D) : width (rows n) s ≤ finrank k D := by
  rw [width,puncture_rows,rows_flip]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i i.property

theorem plane_width_two {a : PlaneRows F₂ I} {x y : Label} {s : Finset I}
    (h : ∀ i ∈ s, ∃ c d : F₂, label a i = c • x + d • y) :
    width (plane a) s ≤ 2 := by
  let m : Fin 2 → ShortIndex → F₂ := ![Function.uncurry x,Function.uncurry y]
  refine le_trans (width_by_columns (flat a) s (D := rows m) ?_) (rows_card m)
  intro i hi
  obtain ⟨c,d,he⟩ := h i hi
  have hh : (fun j => flat a j i) = c • m 0 + d • m 1 := by
    funext j
    exact congrFun (congrFun he j.1) j.2
  rw [hh]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem _ _)) (Submodule.smul_mem _ _ (row_mem _ _))

end Lemmata.MatmulRank23.Binary.Code
