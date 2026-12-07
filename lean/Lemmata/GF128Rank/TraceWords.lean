module

public import Lemmata.GF128Rank.OrbitTransport
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Trace.Defs
public import Lemmata.GF128Rank.TraceWordsCompute
public import Lemmata.GF128Rank.PackedCodes
public import Lemmata.GF128Rank.OperatorWords

/-! TraceAdjoint -/

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

/-- The trace pairing as a linear map to the binary dual space. -/
noncomputable def traceDualMap : GF128 →ₗ[F₂] Module.Dual F₂ GF128 where
  toFun x := (Algebra.trace F₂ GF128).comp (slice x)
  map_add' x y := by
    ext z
    change Algebra.trace F₂ GF128 ((x + y) * z) = _
    rw [add_mul, map_add]
    rfl
  map_smul' b x := by
    ext z
    change Algebra.trace F₂ GF128 ((b • x) * z) = _
    rw [Algebra.smul_mul_assoc, map_smul]
    rfl

@[simp] theorem traceDualMap_apply (x y : GF128) :
    traceDualMap x y = Algebra.trace F₂ GF128 (x * y) := rfl

theorem fieldTrace_one : Algebra.trace F₂ GF128 1 = 1 := by
  change LinearMap.trace F₂ GF128 (slice 1) = 1
  have h : slice 1 = LinearMap.id := by ext y; simp
  rw [h, LinearMap.trace_id, finrank_GF128]
  decide

theorem traceDualMap_injective : Function.Injective traceDualMap := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra! h
  have hh := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) x⁻¹
  rw [traceDualMap_apply, mul_inv_cancel₀ h, fieldTrace_one] at hh
  exact one_ne_zero hh

/-- The trace pairing identifies the field with its full binary dual. -/
noncomputable def traceDual : GF128 ≃ₗ[F₂] Module.Dual F₂ GF128 :=
  LinearEquiv.ofBijective traceDualMap ⟨traceDualMap_injective,
    LinearMap.range_eq_top.mp (by
      apply eq_of_le_of_finrank_le le_top
      rw [finrank_top, Subspace.dual_finrank_eq, LinearMap.finrank_range_of_inj traceDualMap_injective])⟩

@[simp] theorem traceDual_apply (x y : GF128) :
    traceDual x y = Algebra.trace F₂ GF128 (x * y) := rfl

theorem traceDual_symm_pair (x y : GF128) : traceDual x y = traceDual y x := by
  rw [traceDual_apply, traceDual_apply, mul_comm]

/-- Matrix-axis exchange in the trace pairing. -/
noncomputable def traceAdjoint (A : Operator) : Operator :=
  traceDual.symm.toLinearMap.comp (A.dualMap.comp traceDual.toLinearMap)

theorem traceAdjoint_pair (A : Operator) (x y : GF128) :
    traceDual (traceAdjoint A x) y = traceDual x (A y) := by
  change traceDual (traceDual.symm (A.dualMap (traceDual x))) y = _
  rw [traceDual.apply_symm_apply]
  rfl

theorem traceAdjoint_involution (A : Operator) : traceAdjoint (traceAdjoint A) = A := by
  ext x
  apply traceDual.injective
  ext y
  rw [traceAdjoint_pair, traceDual_symm_pair x, traceAdjoint_pair, traceDual_symm_pair y]

/-- Axis exchange is a linear involution over the binary field. -/
noncomputable def traceAdjointEquiv : Operator ≃ₗ[F₂] Operator where
  toFun := traceAdjoint
  invFun := traceAdjoint
  left_inv := traceAdjoint_involution
  right_inv := traceAdjoint_involution
  map_add' A B := by
    ext x
    apply traceDual.injective
    ext y
    simp only [traceAdjoint_pair, LinearMap.add_apply, map_add]
  map_smul' a A := by
    ext x
    apply traceDual.injective
    ext y
    simp only [traceAdjoint_pair, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem traceAdjoint_slice (u : GF128) : traceAdjoint (slice u) = slice u := by
  ext x
  apply traceDual.injective
  ext y
  rw [traceAdjoint_pair, traceDual_apply, traceDual_apply, slice_apply, slice_apply]
  rw [← mul_assoc, mul_comm x u]

theorem traceAdjoint_atom (d c : GF128) :
    traceAdjoint ((traceDual d).smulRight c) = (traceDual c).smulRight d := by
  ext x
  apply traceDual.injective
  ext y
  simp only [traceAdjoint_pair, LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply]
  rw [traceDual_symm_pair x c, smul_eq_mul, smul_eq_mul, mul_comm]

theorem traceAdjoint_rankOne_iff (A : Operator) : IsRankOne (traceAdjoint A) ↔ IsRankOne A := by
  have hforward (B : Operator) (hB : IsRankOne B) : IsRankOne (traceAdjoint B) := by
    obtain ⟨f, c, rfl⟩ := hB
    let d := traceDual.symm f
    have h : traceDual d = f := traceDual.apply_symm_apply f
    rw [← h, traceAdjoint_atom]
    exact ⟨_, _, rfl⟩
  exact ⟨fun h => traceAdjoint_involution A ▸ hforward _ h, hforward A⟩

theorem traceAdjoint_rank (A : Operator) :
    finrank F₂ (range (traceAdjoint A)) = finrank F₂ (range A) := by
  rw [traceAdjoint, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, traceDual.symm.finrank_map_eq,
    finrank_range_dualMap_eq_finrank_range]

/-- The type-3 exchange keeps the normalized common term. -/
theorem typeThree_trace_exchange_common (d : GF128) (hd : d ≠ 0) :
    ((scale d⁻¹ (inv_ne_zero hd)).arrowCongr (scale d⁻¹ (inv_ne_zero hd)))
      (traceAdjoint ((traceDual d).smulRight (1 : GF128))) =
      (traceDual d).smulRight (1 : GF128) := by
  rw [traceAdjoint_atom, scale_conj_rankOne_normalize _ _ hd]
  ext y
  change traceDual 1 ((scale d⁻¹ (inv_ne_zero hd)).symm y) • (1 : GF128) =
    traceDual d y • (1 : GF128)
  simp

end Lemmata.GF128Rank

end

/-! TraceWords -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap Submodule

/-- The packed trace exactly matches the ring-theoretic trace. -/
theorem traceWord_spec (x : BitVec 7) :
    (if traceWord x then (1 : F₂) else 0) = Algebra.trace F₂ GF128 (decodeField x) := by
  change rowVector (xorOfFn (n := 1) (fun i : Fin 7 =>
    if (sliceWord x).getLsbD (8 * i.val) then 1 else 0)) 0 =
      LinearMap.trace F₂ GF128 (slice (decodeField x))
  rw [rowVector_xorOfFn, Finset.sum_apply, LinearMap.trace_eq_matrix_trace F₂ powerBasis,
    ← sliceWord_spec, packedOperator_matrix, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  have he : i.val * 7 + i.val = 8 * i.val := by omega
  change rowVector (if (sliceWord x).getLsbD (8 * i.val) then (1 : BitVec 1) else 0) 0 =
    if (sliceWord x).getLsbD (i.val * 7 + i.val) then 1 else 0
  rw [he]
  cases (sliceWord x).getLsbD (8 * i.val) <;> decide

theorem decodeField_basisMask (j : Fin 7) :
    decodeField ((1 : BitVec 7) <<< j.val) = powerBasis j := by
  apply powerBasis.equivFun.injective
  simp only [decodeField, LinearEquiv.apply_symm_apply, rowVector_unitMask, Basis.equivFun_apply]
  funext k
  simp [Basis.repr_self, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The word-level trace covector decodes to the nondegenerate pairing. -/
theorem traceCovector_spec (x : BitVec 7) : decodeForm (traceCovector x) = traceDual (decodeField x) := by
  have h (z : Fin 128) : traceCovector ⟨z⟩ = traceCovectorCalc ⟨z⟩ := by
    revert z
    decide +kernel
  have hx : traceCovector x = traceCovectorCalc x := h x.toFin
  rw [hx]
  apply powerBasis.ext
  intro j
  change linearForm (rowVector (traceCovectorCalc x)) (powerBasis j) = traceDual (decodeField x) (powerBasis j)
  rw [linearForm_apply_basis, traceDual_apply, traceCovectorCalc, rowVector_packBits, traceWord_spec,
    mulWord_spec, decodeField_basisMask]

private theorem traceCovectorInv_checked (a : Fin 128) :
    traceCovector (traceCovectorInv (⟨a⟩ : BitVec 7)) = ⟨a⟩ := by
  revert a
  decide +kernel

theorem traceCovectorInv_spec (f : BitVec 7) :
    decodeField (traceCovectorInv f) = traceDual.symm (decodeForm f) := by
  apply traceDual.injective
  rw [traceDual.apply_symm_apply, ← traceCovector_spec]
  exact congrArg decodeForm (traceCovectorInv_checked f.toFin)

/-- The packed expansion into columns applies the adjoint to every basis
covector and the conjugation to both axes. -/
theorem traceExchangeWord_spec (common : BitVec 7) (w : BitVec 49)
    (hd : decodeField (traceCovectorInv common) ≠ 0) :
    let d := decodeField (traceCovectorInv common)
    let K := scale d⁻¹ (inv_ne_zero hd)
    packedOperator (traceExchangeWord common w) = K.arrowCongr K (traceAdjoint (packedOperator w)) := by
  let d := decodeField (traceCovectorInv common)
  let K := scale d⁻¹ (inv_ne_zero hd)
  change packedOperator (traceExchangeWord common w) = K.arrowCongr K (traceAdjoint (packedOperator w))
  have hsum : packedOperator w = ∑ j : Fin 7,
      (decodeForm ((1 : BitVec 7) <<< j.val)).smulRight (decodeField (packedColumn w j)) := by
    apply powerBasis.ext
    intro j
    rw [LinearMap.sum_apply]
    have he (k : Fin 7) : decodeForm ((1 : BitVec 7) <<< k.val) (powerBasis j) = if j = k then 1 else 0 := by
      change linearForm (rowVector ((1 : BitVec 7) <<< k.val)) (powerBasis j) = _
      rw [linearForm_apply_basis, rowVector_unitMask]
      simp [Pi.single_apply]
    simp only [LinearMap.smulRight_apply, he, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    apply powerBasis.equivFun.injective
    change powerBasis.equivFun (packedOperator w (powerBasis j)) =
      powerBasis.equivFun (powerBasis.equivFun.symm (rowVector (packedColumn w j)))
    rw [LinearEquiv.apply_symm_apply]
    exact (packedColumn_eval w j).symm
  conv_rhs => rw [hsum]
  change packedOperator (traceExchangeWord common w) =
    K.arrowCongr K (traceAdjointEquiv (∑ j : Fin 7, _))
  rw [traceExchangeWord, packedOperator_xorOfFn, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [packedAtom_operator]
  let u := (1 : BitVec 7) <<< j.val
  let c := decodeField (packedColumn w j)
  let v := traceDual.symm (decodeForm u)
  have hv : traceDual v = decodeForm u := traceDual.apply_symm_apply _
  change (decodeForm (traceCovector (mulWord (traceCovectorInv common) (packedColumn w j)))).smulRight
      (decodeField (mulWord (invWord (traceCovectorInv common)) (traceCovectorInv u))) =
    K.arrowCongr K (traceAdjoint ((decodeForm u).smulRight c))
  rw [traceCovector_spec, mulWord_spec, mulWord_spec, invWord_spec, traceCovectorInv_spec u,
    ← hv, traceAdjoint_atom, traceDual.symm_apply_apply]
  ext y
  change traceDual (d * c) y • (d⁻¹ * v) = K (traceDual c (K.symm y) • v)
  simp only [map_smul, K, scale_symm_apply, inv_inv, scale_apply, traceDual_apply]
  rw [← mul_assoc c d y, mul_comm c d]

end Lemmata.GF128Rank

end
