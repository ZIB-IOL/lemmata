module

public import Lemmata.GF128Rank.Slices
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace Lemmata.GF128Rank

/-- Scalar multiplication by a nonzero field element is a linear equivalence. -/
noncomputable def scale (s : GF128) (hs : s ≠ 0) : GF128 ≃ₗ[F₂] GF128 where
  __ := slice s
  invFun x := s⁻¹ * x
  left_inv x := by simp [hs]
  right_inv x := by simp [hs]

@[simp] theorem scale_apply (s : GF128) (hs : s ≠ 0) (x : GF128) :
    scale s hs x = s * x := rfl

@[simp] theorem scale_symm_apply (s : GF128) (hs : s ≠ 0) (x : GF128) :
    (scale s hs).symm x = s⁻¹ * x := rfl

/-- Change of basis on the two matrix axes transports rank-one operators. -/
theorem rankOne_arrowCongr_iff (L R : GF128 ≃ₗ[F₂] GF128) (A : Operator) :
    IsRankOne (L.arrowCongr R A) ↔ IsRankOne A := by
  constructor
  · rintro ⟨b, c, h⟩
    refine ⟨b.comp L.toLinearMap, R.symm c, ?_⟩
    ext x
    have hh := DFunLike.congr_fun h (L x)
    apply R.injective
    simpa [map_smul] using hh
  · rintro ⟨b, c, rfl⟩
    refine ⟨b.comp L.symm.toLinearMap, R c, ?_⟩
    ext x
    simp

/-- Scaling the output of an operator dilates the field parameter of each slice. -/
theorem scale_output_slice (s : GF128) (hs : s ≠ 0) (x : GF128) :
    (LinearEquiv.refl F₂ GF128).arrowCongr (scale s hs) (slice x) = slice (s * x) := by
  ext y
  simp [mul_assoc]

/-- Simultaneous scaling on the two matrix axes fixes every field slice. -/
theorem scale_conj_slice (s : GF128) (hs : s ≠ 0) (x : GF128) :
    (scale s hs).arrowCongr (scale s hs) (slice x) = slice x := by
  ext y
  simp [mul_left_comm s, hs]

/-- Conjugation scales the output vector of a rank-one term, so choosing the
inverse of that vector normalizes it to one. -/
theorem scale_conj_rankOne_normalize (b : GF128 →ₗ[F₂] F₂) (c : GF128) (hc : c ≠ 0) :
    (scale c⁻¹ (inv_ne_zero hc)).arrowCongr (scale c⁻¹ (inv_ne_zero hc)) (b.smulRight c) =
      (b.comp (scale c⁻¹ (inv_ne_zero hc)).symm.toLinearMap).smulRight (1 : GF128) := by
  ext y
  simp [map_smul, hc]

/-- Applying the same field automorphism to both matrix axes preserves the
multiplication slice space and acts on its field parameter by that automorphism. -/
theorem automorphism_slice (φ : GF128 ≃ₐ[F₂] GF128) (x : GF128) :
    φ.toLinearEquiv.arrowCongr φ.toLinearEquiv (slice x) = slice (φ x) := by
  ext y
  change φ (x * φ.symm y) = φ x * y
  simp

theorem finite_GF128 : Finite GF128 :=
  Finite.of_injective _ powerBasis.equivFun.injective

/-- The common Frobenius symmetry for normalizing affine planes. -/
noncomputable def frobenius : GF128 ≃ₐ[F₂] GF128 := by
  let : Finite GF128 := finite_GF128
  exact FiniteField.frobeniusAlgEquiv F₂ GF128 2

@[simp] theorem frobenius_apply (x : GF128) : frobenius x = x ^ 2 := by
  unfold frobenius
  change x ^ Fintype.card F₂ = x ^ 2
  rw [ZMod.card]

end Lemmata.GF128Rank
