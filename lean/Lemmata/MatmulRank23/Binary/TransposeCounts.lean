module

public import Lemmata.MatmulRank23.Binary.BeamDim

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def flipCell : Cell ≃ Cell where
  toFun x i j := x j i
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem flip_zero : flipCell 0 = 0 := rfl

@[simp] theorem flip_ne {x : Cell} : flipCell x ≠ 0 ↔ x ≠ 0 :=
  not_congr (flipCell.injective.eq_iff (a := x) (b := 0))

@[simp] theorem flip_twice (x : Cell) : flipCell (flipCell x) = x := rfl

theorem flip_unit (x : Cell) : kind (flipCell x) = .unit ↔ kind x = .unit := by
  revert x; decide

theorem flip_tile (i j : Axis) : flipCell (tile i j) = tile j i := by
  funext r s; exact mul_comm _ _

theorem flip_through (i j : Axis) (x : Cell) :
    flipCell x ∈ through i j ↔ x ∈ through j i := by
  simp only [in_through,flip_ne]
  have hp (a : Cell) : pairCell a (flipCell x) = pairCell (flipCell a) x := by
    exact sum_comm
  have he (r s) : flipCell (strike r s) = strike s r := by
    funext l t; exact mul_comm _ _
  have hh : flipCell (tangentAt i j) = tangentAt j i := by
    change flipCell (strike (i+1) j) + flipCell (strike i (j+1)) = _
    rw [he,he,add_comm]
    rfl
  rw [hp,hp,he,hh]

theorem sum_flip {s t : Finset Cell} (m : Cell → ℕ) (he : ∀ x, flipCell x ∈ t ↔ x ∈ s) :
    ∑ x ∈ s, m (flipCell x) = ∑ x ∈ t, m x := by
  apply sum_bij' (fun x _ => flipCell x) (fun x _ => flipCell x)
  · exact fun x hx => (he x).mpr hx
  · exact fun x hx => (he _).mp hx
  all_goals intros; rfl

theorem ArrayCounts.flip {m : Cell → ℕ} {k : ℕ} (h : ArrayCounts m k) :
    ArrayCounts (m ∘ flipCell) k := by
  constructor
  · exact (sum_flip (s := univ.erase 0) (t := univ.erase 0) m (fun x => by simp)).trans h.size
  · intro i j
    exact (sum_flip m (flip_through j i)).trans_le (h.local_bound j i)

theorem flip_patch {I : Type} [Fintype I] (g : Grid I) (x : Cell) :
    patch (transposeGrid g) x = patch g (flipCell x) := by
  ext j
  rw [in_patch,in_patch,← flipCell.injective.eq_iff (a := cell g j),flip_twice]
  rfl

end Lemmata.MatmulRank23.Binary.Code
