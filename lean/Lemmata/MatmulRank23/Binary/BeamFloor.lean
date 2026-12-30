module

public import Lemmata.MatmulRank23.Binary.BeamOne

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem lit_line {I : Type} [Fintype I] {q : Axis → I → F₂} {v : Vec}
    (h : ∀ i ∈ lit q, atPos q i = v) : finrank F₂ (rows q) ≤ 1 := by
  let m := fun _ : Unit => v
  rw [← width_univ]
  apply le_trans _ (show finrank F₂ (rows m) ≤ 1 from (rows_card m).trans (by simp))
  apply width_by_columns
  intro i _
  change atPos q i ∈ rows m
  by_cases hi : i ∈ lit q
  · exact (h i hi).symm ▸ (show v ∈ rows m from row_mem m ())
  · exact (not_not.mp (mt lit_iff.mpr hi)).symm ▸ Submodule.zero_mem _

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.active_cell {i} (hi : i ∈ lit q) : cell (transposeGrid g) i ≠ 0 :=
  flip_ne.mpr (mem_filter.mp (h.lit_grid hi)).2

omit [Fintype A] in
theorem ArrayData.lit_nonempty : (lit q).Nonempty :=
  card_pos.mp (by have := h.many; omega)

theorem ArrayData.beam_floor : k ≤ finrank F₂ (beams (transposeGrid g) q univ) := by
  by_contra! hh
  have := h.range
  obtain ⟨_,v,hv⟩ := single_row (fun _ hi => h.active_cell hi) h.lit_nonempty (by omega)
  have := lit_line (v := v) (fun i hi => (hv i hi).2)
  have := h.extra
  obtain ⟨j,hj⟩ := h.lit_nonempty
  obtain ⟨t,ht⟩ := ray_exists (h.active_cell hj)
  have he := Submodule.finrank_eq_zero.mp
    (show finrank F₂ (beams (transposeGrid g) q univ) = 0 by omega)
  have hm := beam_mem (transposeGrid g) q (mem_univ j) t
  rw [he,Submodule.mem_bot] at hm
  exact beam_ne ht (lit_iff.mp hj) hm

theorem ArrayData.unit_range : 1 ≤ unitCount (sizes g b n) ∧
    2 * unitCount (sizes g b n) + k ≤ 7 := by
  have := h.beam_floor
  have := h.split_count
  exact ⟨by omega,h.sizes_valid.units⟩

end Lemmata.MatmulRank23.Binary.Code
