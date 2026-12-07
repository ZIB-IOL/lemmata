module

public import Lemmata.GF128Rank.FieldBits
public import Lemmata.GF128Rank.ProjectionBits
public import Lemmata.GF128Rank.RankTwoFactors

@[expose] public section

namespace Lemmata.GF128Rank

theorem mem_allFieldWords (w : BitVec 7) : w ∈ allFieldWords := by
  refine List.mem_map.mpr ⟨w.toNat, List.mem_range.mpr w.toFin.isLt, ?_⟩
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt w.toFin.isLt

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem invWord_checked (w : Fin 128) :
    let a : BitVec 7 := ⟨w⟩
    a ≠ 0 → mulWord a (invWord a) = 1 := by
  revert w
  decide +kernel

theorem invWord_spec (w : BitVec 7) : decodeField (invWord w) = (decodeField w)⁻¹ := by
  by_cases hw : w = 0
  · subst w
    have h : invWord 0 = 0 := by decide +kernel
    rw [h, decodeField_zero, inv_zero]
  · have hh := congrArg decodeField (invWord_checked w.toFin hw)
    change decodeField (mulWord w (invWord w)) = decodeField 1 at hh
    rw [mulWord_spec, decodeField_one] at hh
    exact eq_inv_of_mul_eq_one_right hh

/-- Decode a mask as a covector on the fixed field basis. -/
noncomputable def decodeForm (w : BitVec 7) : GF128 →ₗ[F₂] F₂ :=
  linearForm (rowVector w)

theorem decodeForm_apply (a x : BitVec 7) :
    decodeForm a (decodeField x) = if paritySeven (a &&& x) then 1 else 0 := by
  rw [decodeField_eq_sum, map_sum, dotSeven_spec]
  simp only [map_smul, smul_eq_mul, decodeForm, linearForm_apply_basis, mul_comm]

theorem decodeForm_surjective : Function.Surjective decodeForm := by
  intro f
  refine ⟨packCoordinates (f ∘ powerBasis), ?_⟩
  apply powerBasis.ext
  intro i
  simp [decodeForm]

theorem applyWord_spec (a : BitVec 49) (x : BitVec 7) :
    decodeField (applyWord a x) = packedOperator a (decodeField x) := by
  apply powerBasis.equivFun.injective
  funext i
  have hh : powerBasis.equivFun (decodeField (applyWord a x)) i = rowVector (applyWord a x) i := by
    simp only [decodeField, LinearEquiv.apply_symm_apply]
  rw [hh, applyWord, rowVector_packBits, dotSeven_spec, decodeField_eq_sum x,
    map_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hr := congrFun (congrFun (packedRows_eq_matrix (m := 7) (n := 7) a) i) j
  change rowVector (packedRows (m := 7) (n := 7) a i) j = matrixOfPacked a i j at hr
  rw [hr, ← packedOperator_matrix, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]

theorem packedOperator_xorOfFn {r : ℕ} (a : Fin r → BitVec 49) :
    packedOperator (xorOfFn a) = ∑ i, packedOperator (a i) := by
  simp only [packedOperator, rowVector_xorOfFn, map_sum]

theorem sliceWord_spec (a : BitVec 7) :
    packedOperator (sliceWord a) = slice (decodeField a) := by
  rw [sliceWord, packedOperator_xorOfFn, decodeField_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  unfold rowVector
  split
  · rw [one_smul, packedSlice_operator]
  · rw [zero_smul]
    have hz : rowVector (0 : BitVec 49) = 0 := rowVector_zero
    rw [packedOperator, hz, map_zero]

theorem packedOperator_injective : Function.Injective packedOperator :=
  flatOperator.injective.comp rowVector_injective

theorem packedOperator_surjective : Function.Surjective packedOperator := by
  intro A
  exact ⟨packCoordinates (flatOperator.symm A), by
    simp only [packedOperator, rowVector_packCoordinates, LinearEquiv.apply_symm_apply]⟩

end Lemmata.GF128Rank
