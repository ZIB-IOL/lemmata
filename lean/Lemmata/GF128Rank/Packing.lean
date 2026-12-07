module

public import Lemmata.GF128Rank.Slices
public import Lemmata.GF128Rank.BinaryRank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Lemmata.GF128Rank

/-- Pack coordinates from least to most significant bit. -/
def packCoordinates : {n : ℕ} → (Fin n → F₂) → BitVec n
  | 0, _ => 0
  | _ + 1, x => (packCoordinates (x ∘ Fin.succ)).concat (x 0 == 1)

@[simp] theorem rowVector_packCoordinates {n : ℕ} (x : Fin n → F₂) :
    rowVector (packCoordinates x) = x := by
  induction n with
  | zero =>
    funext j
    exact j.elim0
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change rowVector ((packCoordinates (x ∘ Fin.succ)).concat (x 0 == 1)) 0 = x 0
      rcases eq_zero_or_one (x 0) with h | h <;>
        simp [rowVector, h]
    · have h := congrFun (ih (x ∘ Fin.succ)) k
      change rowVector ((packCoordinates (x ∘ Fin.succ)).concat (x 0 == 1)) k.succ = x k.succ
      simpa only [rowVector, Fin.val_succ, BitVec.getLsbD_concat_succ, Function.comp_apply] using h

@[simp] theorem packCoordinates_rowVector {n : ℕ} (x : BitVec n) :
    packCoordinates (rowVector x) = x := by
  apply rowVector_injective
  simp

theorem rowVector_xorOfFn {n d : ℕ} (f : Fin d → BitVec n) :
    rowVector (xorOfFn f) = ∑ i, rowVector (f i) := by
  induction d with
  | zero => simp [xorOfFn]
  | succ d ih =>
    rw [xorOfFn, rowVector_xor, ih, Fin.sum_univ_succ]
    rfl

/-- The row-major flattening equivalence followed by the change from matrices
in the fixed polynomial basis to operators. -/
noncomputable def flatOperator : (Fin 49 → F₂) ≃ₗ[F₂] Operator :=
  (LinearEquiv.funCongrLeft F₂ F₂ (finProdFinEquiv (m := 7) (n := 7))).trans
    ((LinearEquiv.curry F₂ F₂ (Fin 7) (Fin 7)).trans
      (({ Matrix.of with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (Fin 7 → Fin 7 → F₂) ≃ₗ[F₂] Matrix (Fin 7) (Fin 7) F₂).trans
          (LinearMap.toMatrix powerBasis powerBasis).symm))

noncomputable def packedOperator (x : BitVec 49) : Operator :=
  flatOperator (rowVector x)

theorem packedOperator_xor (x y : BitVec 49) :
    packedOperator (x ^^^ y) = packedOperator x + packedOperator y := by
  simp [packedOperator, rowVector_xor, map_add]

theorem packedOperator_matrix (x : BitVec 49) :
    LinearMap.toMatrix powerBasis powerBasis (packedOperator x) =
      matrixOfPacked (m := 7) (n := 7) x := by
  unfold packedOperator flatOperator
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  ext i j
  change rowVector x (finProdFinEquiv (i, j)) =
    (if x.getLsbD (i.val * 7 + j.val) then 1 else 0)
  simp [rowVector, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem packedAtom_matrix (a b : BitVec 7) (i j : Fin 7) :
    LinearMap.toMatrix powerBasis powerBasis (packedOperator (packedAtom a b)) i j =
      rowVector a i * rowVector b j := by
  rw [packedOperator_matrix]
  have hidx : i.val * 7 + j.val < 49 := by omega
  change rowVector (packedAtom a b) ⟨i.val * 7 + j.val, hidx⟩ = _
  rw [packedAtom, rowVector_packBits]
  have hdiv : (i.val * 7 + j.val) / 7 = i.val := by omega
  have hmod : (i.val * 7 + j.val) % 7 = j.val := by omega
  change (if a.getLsbD ((i.val * 7 + j.val) / 7) &&
      b.getLsbD ((i.val * 7 + j.val) % 7) then 1 else 0) = _
  rw [hdiv, hmod]
  unfold rowVector
  cases ha : a.getLsbD i.val <;> cases hb : b.getLsbD j.val <;>
    simp only [Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ite_false, ite_true, mul_zero, mul_one]

theorem packedAtom_operator (a b : BitVec 7) :
    packedOperator (packedAtom a b) =
      (powerBasis.constr F₂ (rowVector b)).smulRight (powerBasis.equivFun.symm (rowVector a)) := by
  apply (LinearMap.toMatrix powerBasis powerBasis).injective
  ext i j
  rw [packedAtom_matrix, LinearMap.toMatrix_apply, LinearMap.smulRight_apply,
    Module.Basis.constr_basis, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  change rowVector a i = powerBasis.equivFun (powerBasis.equivFun.symm (rowVector a)) i
  rw [LinearEquiv.apply_symm_apply]

/-- The packed enumeration by outer products is complete, including zero. -/
theorem rankOne_iff_packedAtom (A : Operator) :
    IsRankOne A ↔ ∃ a b : BitVec 7, A = packedOperator (packedAtom a b) := by
  constructor
  · rintro ⟨l, c, rfl⟩
    let a := packCoordinates (powerBasis.equivFun c)
    let b := packCoordinates (l ∘ powerBasis)
    refine ⟨a, b, ?_⟩
    rw [packedAtom_operator]
    simp only [a, b, rowVector_packCoordinates, LinearEquiv.symm_apply_apply]
    have h : powerBasis.constr F₂ (l ∘ powerBasis) = l := by
      apply powerBasis.ext
      intro i
      simp
    rw [h]
  · rintro ⟨a, b, rfl⟩
    rw [packedAtom_operator]
    exact ⟨_, _, rfl⟩

private theorem packedSlice_coefficients (i j k : Fin 7) :
    rowVector (packedSlice i) (finProdFinEquiv (k, j)) = tensor i j k := by
  revert i j k
  decide +kernel

theorem packedSlice_operator (i : Fin 7) :
    packedOperator (packedSlice i) = slice (powerBasis i) := by
  apply (LinearMap.toMatrix powerBasis powerBasis).injective
  ext k j
  calc
    _ = rowVector (packedSlice i) (finProdFinEquiv (k,j)) := by
      change ((LinearMap.toMatrix powerBasis powerBasis)
        ((LinearMap.toMatrix powerBasis powerBasis).symm
          (Matrix.of fun a b => rowVector (packedSlice i) (finProdFinEquiv (a,b))))) k j = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    _ = tensor i j k := packedSlice_coefficients i j k
    _ = _ := by
      rw [tensor_eq_coordinates, LinearMap.toMatrix_apply, slice_apply]
      rfl

end Lemmata.GF128Rank
