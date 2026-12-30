module

public import Lemmata.MatmulRank23.Binary.BeamFloor

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem ArrayCounts.two {m : Cell → ℕ} {k} (h : ArrayCounts m k) {x : Cell} (hx : x ≠ 0) :
    m x ≤ 2 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, x ∈ through i j := by
    rcases classify_cell hx with hu|⟨i,j,he⟩
    · obtain ⟨j,hj⟩ := dirs _ (mix_unit _ (in_invertibles.mp hu) 0)
      exact ⟨0,j,through_iff.mpr (Or.inr ⟨in_invertibles.mp hu,hj.symm⟩)⟩
    · exact ⟨i,j,through_iff.mpr (Or.inl he)⟩
  exact (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hij).trans (h.local_bound i j)

def dyadRow (i : Axis) := univ.filter (fun x => x ≠ 0 ∧ kind x = rowKind i)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.slot_bound {w : I → F₂} (hw : w ∈ rows q) {x : Cell} (hx : x ≠ 0) :
    ((support w).filter (fun j => cell (transposeGrid g) j = x)).card ≤ sizes g b n x := by
  let a := (support w).filter (fun j => cell (transposeGrid g) j = x)
  have ha : a ⊆ patch g (flipCell x) := by
    rw [← flip_patch]
    exact fun _ hi => in_patch.mpr (mem_filter.mp hi).2
  have hn := flip_ne.mpr hx
  have hd : DistinctOn (inputs b q) a :=
    fun i hi j hj => h.diff _ hn _ (ha hi) _ (ha hj)
  have hh := affine_bound hd (rows_sub_inputs b q hw)
    (fun _ hi => mem_support.mp (mem_filter.mp hi).1)
  apply affine_two _ (h.sizes_valid.two hx)
  unfold sizes reduced
  rw [flip_patch]
  exact hh.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((width_mono _ ha).trans (h.patch_cost hn)))

theorem ArrayData.row_mass {r : Axis} {w : I → F₂} (hw : w ∈ rows q)
    (hs : ∀ i ∈ support w, kind (cell (transposeGrid g) i) = rowKind r) :
    (support w).card + unitCount (sizes g b n) ≤ 6 := by
  have ha : support w ⊆ cells (transposeGrid g) (dyadRow r) := by
    intro i hi
    exact in_cells.mpr (mem_filter.mpr ⟨mem_univ _,h.active_cell (support_lit hw hi),hs i hi⟩)
  rw [sub_count ha]
  exact le_trans (Nat.add_le_add_right
    (sum_le_sum fun _ hx => h.slot_bound hw (mem_filter.mp hx).2.1) _) (h.sizes_valid.row r)

end Lemmata.MatmulRank23.Binary.Code
