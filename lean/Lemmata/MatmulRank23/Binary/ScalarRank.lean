module

public import Lemmata.MatmulRank23.Binary.Codes
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Matrix

variable {k L I A : Type} [Field k] [Field L] [Fintype I] [Fintype A]

theorem corner_rank (r s : ℕ) :
    (fromBlocks (1 : Matrix (Fin r) (Fin r) k) (0 : Matrix (Fin r) (Fin s) k)
      0 (0 : Matrix (Fin s) (Fin s) k)).rank = r := by
  let D := fromBlocks (1 : Matrix (Fin r) (Fin r) k) (0 : Matrix (Fin r) (Fin s) k)
    0 (0 : Matrix (Fin s) (Fin s) k)
  apply le_antisymm
  · have hh : Function.support D.row ⊆ ↑(Finset.univ.image Sum.inl : Finset (Fin r ⊕ Fin s)) := by
      rintro (i|i) hi
      · simp
      · exfalso
        apply hi
        funext j
        cases j <;> rfl
    simpa [Finset.card_image_of_injective _ Sum.inl_injective] using
      D.rank_le_card_of_support_subset _ hh
  · have hh := D.rank_submatrix_le Sum.inl Sum.inl
    change (1 : Matrix (Fin r) (Fin r) k).rank ≤ _ at hh
    simpa using hh

theorem square_rank_map (f : k →+* L) (M : Matrix I I k) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V,U,e,hv,hu,he⟩ := M.exists_rank_normal_form
  have h : V.map f * M.map f * U.map f =
      (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) L) 0 0
        (0 : Matrix (Fin (Fintype.card I - M.rank)) (Fin (Fintype.card I - M.rank)) L)).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, he]
    ext i j
    simp only [map_apply, submatrix_apply]
    cases e i <;> cases e j <;> simp [one_apply]
  have hv' : IsUnit (V.map f) := hv.map f.mapMatrix
  have hu' : IsUnit (U.map f) := hu.map f.mapMatrix
  have hh := congrArg Matrix.rank h
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu'),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hv'),
    rank_submatrix, corner_rank] at hh
  exact hh

theorem rank_map (f : k →+* L) (M : Matrix A I k) : (M.map f).rank = M.rank := by
  classical
  cases isEmpty_or_nonempty A with
  | inl ha =>
    have h₁ := M.rank_le_card_height
    have h₂ := (M.map f).rank_le_card_height
    simp at h₁ h₂
    exact h₂.trans h₁.symm
  | inr ha =>
    cases isEmpty_or_nonempty I with
    | inl hi =>
      have h₁ := M.rank_le_card_width
      have h₂ := (M.map f).rank_le_card_width
      simp at h₁ h₂
      exact h₂.trans h₁.symm
    | inr hi =>
      let r : A ⊕ I → A := Sum.elim id fun _ => ha.some
      let c : A ⊕ I → I := Sum.elim (fun _ => hi.some) id
      have hp {R : Type} [Field R] (X : Matrix A I R) :
          (X.submatrix r c).rank = X.rank :=
        le_antisymm (X.rank_submatrix_le r c) ((X.submatrix r c).rank_submatrix_le Sum.inl Sum.inr)
      rw [← hp (M.map f), ← hp M]
      exact square_rank_map f (M.submatrix r c)

end Lemmata.MatmulRank23.Binary.Code
