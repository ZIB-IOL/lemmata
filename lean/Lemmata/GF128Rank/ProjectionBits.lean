module

public import Lemmata.GF128Rank.Packing
public import Mathlib.LinearAlgebra.Matrix.Bilinear

@[expose] public section

namespace Lemmata.GF128Rank

private theorem paritySeven_checked (w : Fin 128) :
    (if paritySeven (⟨w⟩ : BitVec 7) then (1 : F₂) else 0) =
      ∑ i : Fin 7, rowVector (⟨w⟩ : BitVec 7) i := by
  revert w
  decide +kernel

theorem rowVector_and {n : ℕ} (a b : BitVec n) (i : Fin n) :
    rowVector (a &&& b) i = rowVector a i * rowVector b i := by
  simp only [rowVector, BitVec.getLsbD_and]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> simp

/-- Packed dot product agrees with the field-valued coordinate dot product. -/
theorem dotSeven_spec (a b : BitVec 7) :
    (if paritySeven (a &&& b) then (1 : F₂) else 0) =
      ∑ i : Fin 7, rowVector a i * rowVector b i := by
  have h := paritySeven_checked (a &&& b).toFin
  change (if paritySeven (a &&& b) then (1 : F₂) else 0) =
    ∑ i : Fin 7, rowVector (a &&& b) i at h
  simpa only [rowVector_and] using h

theorem packedLeftRow_spec {l : ℕ} (p : BitVec (l * 7)) (w : BitVec 49) (i : Fin l) (j : Fin 7) :
    rowVector (packedLeftRow p w i) j =
      (matrixOfPacked (m := l) (n := 7) p * matrixOfPacked (m := 7) (n := 7) w) i j := by
  rw [packedLeftRow, rowVector_xorOfFn, Finset.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have h := congrFun (congrFun (packedRows_eq_matrix (m := 7) (n := 7) w) k) j
  change rowVector (packedRows (m := 7) (n := 7) w k) j = matrixOfPacked w k j at h
  change rowVector (if p.getLsbD (i.val * 7 + k.val) then packedRows (m := 7) (n := 7) w k else 0) j =
    (if p.getLsbD (i.val * 7 + k.val) then 1 else 0) * matrixOfPacked w k j
  split <;> simp [h]

theorem projectedMatrixBits_spec {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r)) (w : BitVec 49) :
    matrixOfPacked (m := l) (n := r) (projectPacked p q w) =
      matrixOfPacked (m := l) (n := 7) p * matrixOfPacked (m := 7) (n := 7) w *
        matrixOfPacked (m := 7) (n := r) q := by
  ext i j
  let k := finProdFinEquiv (m := l) (n := r) (i, j)
  have hk : k.val = i.val * r + j.val := by
    change j.val + r * i.val = _
    ac_rfl
  have hh : matrixOfPacked (m := l) (n := r) (projectPacked p q w) i j =
      rowVector (projectPacked p q w) k := by
    simp only [matrixOfPacked, Matrix.of_apply, rowVector, hk]
  rw [hh, projectPacked, rowVector_packBits, hk]
  have hr : 0 < r := j.pos
  have hdiv : (i.val * r + j.val) / r = i.val := by
    rw [Nat.mul_comm i.val, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * r + j.val) % r = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  rw [hdiv, hmod]
  have hi : i.val < (List.ofFn (packedLeftRow p w)).length := by simp
  have hj : j.val < (List.ofFn (packedRightColumn q)).length := by simp
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  simp only [Option.getD_some, List.getElem_ofFn, dotSeven_spec, packedLeftRow_spec,
    packedRightColumn, rowVector_packBits, matrixOfPacked, Matrix.of_apply, Matrix.mul_apply]

end Lemmata.GF128Rank
