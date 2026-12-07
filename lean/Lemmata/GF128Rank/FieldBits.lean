module

public import Lemmata.GF128Rank.Packing
public import Lemmata.GF128Rank.Symmetry
public import Lemmata.GF128Rank.FieldWordOps

@[expose] public section

namespace Lemmata.GF128Rank

/-- Interpret the seven bits in the fixed polynomial basis of the field. -/
noncomputable def decodeField (w : BitVec 7) : GF128 :=
  powerBasis.equivFun.symm (rowVector w)

/-- Encode a field element in the polynomial basis used by the search. -/
noncomputable def encodeField (u : GF128) : BitVec 7 :=
  packCoordinates (powerBasis.equivFun u)

@[simp] theorem decodeField_encodeField (u : GF128) : decodeField (encodeField u) = u := by
  simp [decodeField, encodeField]

@[simp] theorem encodeField_decodeField (w : BitVec 7) : encodeField (decodeField w) = w := by
  simp only [decodeField, encodeField, LinearEquiv.apply_symm_apply, packCoordinates_rowVector]

theorem decodeField_injective : Function.Injective decodeField :=
  powerBasis.equivFun.symm.injective.comp rowVector_injective

theorem decodeField_xor (u v : BitVec 7) :
    decodeField (u ^^^ v) = decodeField u + decodeField v := by
  simp only [decodeField, rowVector_xor, map_add]

@[simp] theorem decodeField_zero : decodeField 0 = 0 := by
  simp [decodeField]

theorem decodeField_eq_sum (w : BitVec 7) :
    decodeField w = ∑ i, rowVector w i • powerBasis i := by
  simp only [decodeField, Module.Basis.equivFun_symm_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem mulWordBasis_checked (a : Fin 16) :
    ∀ (b : Fin 8) (j k : Fin 7),
      let u := BitVec.ofNat 7 (a.val * 8 + b.val)
      rowVector (mulWordBasis u j) k = ∑ i, rowVector u i * tensor i j k := by
  fin_cases a <;> decide +kernel

private theorem mulWordBasis_coefficients (u : BitVec 7) (j k : Fin 7) :
    rowVector (mulWordBasis u j) k = ∑ i, rowVector u i * tensor i j k := by
  have hu := u.toFin.isLt
  let a : Fin 16 := ⟨u.toNat / 8, by omega⟩
  let b : Fin 8 := ⟨u.toNat % 8, by omega⟩
  have h : BitVec.ofNat 7 (a.val * 8 + b.val) = u := by
    apply BitVec.eq_of_toNat_eq
    change (u.toNat / 8 * 8 + u.toNat % 8) % 128 = u.toNat
    omega
  simpa only [h] using mulWordBasis_checked a b j k

theorem mulWordBasis_spec (w : BitVec 7) (j : Fin 7) :
    decodeField (mulWordBasis w j) = decodeField w * powerBasis j := by
  apply powerBasis.equivFun.injective
  funext k
  rw [decodeField_eq_sum w, Finset.sum_mul, map_sum, Finset.sum_apply]
  have hleft : powerBasis.equivFun (decodeField (mulWordBasis w j)) k =
      rowVector (mulWordBasis w j) k := by simp only [decodeField, LinearEquiv.apply_symm_apply]
  rw [hleft]
  refine (mulWordBasis_coefficients w j k).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, tensor_eq_coordinates]

/-- The bitwise computation agrees with multiplication in the proved field. -/
theorem mulWord_spec (a b : BitVec 7) :
    decodeField (mulWord a b) = decodeField a * decodeField b := by
  rw [decodeField_eq_sum b, Finset.mul_sum]
  change powerBasis.equivFun.symm (rowVector (mulWord a b)) = _
  rw [mulWord, rowVector_xorOfFn, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change decodeField (if b.getLsbD i.val then mulWordBasis a i else 0) =
    decodeField a * (rowVector b i • powerBasis i)
  unfold rowVector
  split <;> simp only [decodeField_zero, zero_smul, one_smul, mul_zero, mulWordBasis_spec]

@[simp] theorem decodeField_one : decodeField 1 = 1 := by
  have h : rowVector (1 : BitVec 7) = Pi.single 0 (1 : F₂) := by decide +kernel
  rw [decodeField, h]
  have he : Pi.single (0 : Fin 7) (1 : F₂) = powerBasis.equivFun (powerBasis 0) := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [he, LinearEquiv.symm_apply_apply, powerBasis_apply]
  simp

theorem squareWord_spec (a : BitVec 7) : decodeField (squareWord a) = frobenius (decodeField a) := by
  rw [squareWord, mulWord_spec, frobenius_apply, pow_two]

end Lemmata.GF128Rank
