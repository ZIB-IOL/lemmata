module

public import Lemmata.MatmulRank23.Binary.Omission

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem three_halves {d m : ℕ} (hm : m < 2 ^ d) (hd : d ≤ 2) : 2*m ≤ 3*d := by
  interval_cases d <;> norm_num at hm ⊢ <;> omega

theorem affine_two {d m : ℕ} (hm : 2*m ≤ 2 ^ d) (hd : d ≤ 2) : m ≤ d := by
  interval_cases d <;> norm_num at hm ⊢ <;> omega

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable {s : Finset Cell} {t : Finset I}
include h

variable (hs : 0 ∉ s) (h2 : ∀ x ∈ s, charge (baseCode g b n) (patch g x) ≤ 2)
include hs h2

theorem ArrayData.cells_count :
    2 * (cells g s).card ≤ 3 * charge (baseCode g b n) (cells g s) := by
  rw [charge_cells _ h.split,mul_sum]
  have he : (cells g s).card = ∑ x ∈ s, (patch g x).card :=
    (sum_card_fiberwise_eq_card_filter univ s (cell g)).symm
  rw [he,mul_sum]
  apply sum_le_sum
  intro x hx
  have hn : x ≠ 0 := fun he => hs (he ▸ hx)
  exact three_halves ((distinct_bound (h.diff x hn) (fun j _ => h.second j)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (h.patch_cost hn))) (h2 _ hx)

theorem ArrayData.flag_count {w : I → F₂} (hw : w ∈ rows q) (ht : support w ⊆ cells g s) :
    (support w).card ≤ charge (baseCode g b n) (cells g s) := by
  rw [charge_cells _ h.split,sub_count ht]
  apply sum_le_sum
  intro x hx
  have hn : x ≠ 0 := fun he => hs (he ▸ hx)
  let a := (support w).filter (fun i => cell g i = x)
  have ha : a ⊆ patch g x := fun _ hi => in_patch.mpr (mem_filter.mp hi).2
  have hd : DistinctOn (inputs b q) a :=
    fun i hi j hj => h.diff _ hn _ (ha hi) _ (ha hj)
  have hh := affine_bound hd (rows_sub_inputs b q hw)
    (fun _ hi => mem_support.mp (mem_filter.mp hi).1)
  exact affine_two (hh.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((width_mono _ ha).trans (h.patch_cost hn)))) (h2 _ hx)

end Lemmata.MatmulRank23.Binary.Code
