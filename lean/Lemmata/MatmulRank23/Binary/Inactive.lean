module

public import Lemmata.MatmulRank23.Binary.ArrayRow

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.input_bound (d : Axis) :
    width (rows (inputs b q)) (inRow g d) ≤ rowCount (sizes g b n) d := by
  apply (width_cells _ (transposeGrid g) (dyadRow d)).trans
  apply sum_le_sum
  intro x hx
  unfold sizes reduced
  rw [flip_patch]
  exact h.patch_cost (flip_ne.mpr (mem_filter.mp hx).2.1)

theorem ArrayData.heavy :
    ∃ d, 4 + width (rows q) (inRow g d) ≤ rowCount (sizes g b n) d := by
  obtain ⟨d,hd⟩ := h.big_row
  exact ⟨d,hd.trans (h.input_bound _)⟩

theorem ArrayData.at_most_two : unitCount (sizes g b n) ≤ 2 := by
  obtain ⟨d,hd⟩ := h.heavy
  have := h.sizes_valid.row d
  omega

theorem ArrayData.inactive (he : unitCount (sizes g b n) = 2) :
    ∃ d, rowCount (sizes g b n) d = 4 ∧ Disjoint (inRow g d) (lit q) := by
  obtain ⟨d,hd⟩ := h.heavy
  have := h.sizes_valid.row d
  refine ⟨d,by omega,disjoint_left.mpr ?_⟩
  intro i hi hj
  obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
  have hz := Submodule.finrank_eq_zero.mp (show width (rows q) (inRow g d) = 0 by omega)
  have hh : restrict F₂ (inRow g d) (q l) ∈ puncture (rows q) (inRow g d) :=
    ⟨_,row_mem q l,rfl⟩
  rw [hz,Submodule.mem_bot] at hh
  exact hl (congrFun hh ⟨i,hi⟩)

omit [Fintype A] in
theorem ArrayData.lit_word (hk : k = 1) : ∃ w ∈ rows q, support w = lit q := by
  obtain ⟨i,hi⟩ := h.lit_nonempty
  obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
  refine ⟨q l,row_mem q l,Subset.antisymm (support_lit (row_mem q l)) ?_⟩
  intro j hj
  obtain ⟨t,ht⟩ := (mem_filter.mp hj).2
  have he := unique_word (h.extra.trans hk).le (row_mem q l) (row_mem q t)
    (fun he => hl (congrFun he i)) (fun he => ht (congrFun he j))
  rw [he]
  exact mem_support.mpr ht

theorem ArrayData.one_beam (hk : k = 1) (he : finrank F₂ (beams (transposeGrid g) q univ) ≤ 1) :
    unitCount (sizes g b n) = 1 ∧ (lit q).card = 5 ∧
      ∃ d, lit q ⊆ inRow g d := by
  obtain ⟨d,v,hv⟩ := single_row (fun _ hi => h.active_cell hi) h.lit_nonempty he
  obtain ⟨w,hw,hz⟩ := h.lit_word hk
  have hl := h.row_mass (r := d) hw (fun i hi => (hv i (hz ▸ hi)).1)
  rw [hz] at hl
  have := h.many
  have := h.unit_range.1
  exact ⟨by omega,by omega,d,fun i hi => in_cells.mpr
    (mem_filter.mpr ⟨mem_univ _,h.active_cell hi,(hv i hi).1⟩)⟩

theorem ArrayData.tight (hk : k = 1) :
    12 + finrank F₂ (beams (transposeGrid g) q univ) = 11 + k + unitCount (sizes g b n) := by
  have := h.split_count
  have := h.at_most_two
  have := h.beam_floor
  by_contra hn
  have := (h.one_beam hk (by omega)).1
  omega

end Lemmata.MatmulRank23.Binary.Code
