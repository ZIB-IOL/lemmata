module

public import Lemmata.GF128Rank.SmallMatrixCompute
public import Std.Tactic.BVDecide
public meta import Std.Tactic.BVDecide.Reflect
public import Lemmata.GF128Rank.ProjectionPrune
public import Lemmata.GF128Rank.FieldWordOps
public meta import Std.Tactic.BVDecide

/-! SmallMatrixBits -/

@[expose] public section

namespace Lemmata.GF128Rank

private theorem allFin7 {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (i : Fin 7) : P i := by
  rcases i with ⟨k,hk⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  all_goals assumption

@[local simp] private theorem valFin7_2 : (2 : Fin 7).val = 2 := rfl
@[local simp] private theorem valFin7_3 : (3 : Fin 7).val = 3 := rfl
@[local simp] private theorem valFin7_4 : (4 : Fin 7).val = 4 := rfl
@[local simp] private theorem valFin7_5 : (5 : Fin 7).val = 5 := rfl
@[local simp] private theorem valFin7_6 : (6 : Fin 7).val = 6 := rfl

@[simp] theorem ofMatrixWord_matrixWord (w : BitVec 49) :
    ofMatrixWord (matrixWord w) = w := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  simp only [ofMatrixWord, matrixWord, Nat.toUInt64, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
    UInt64.toNat_ofNat']
  omega

theorem matrixWord_ofMatrixWord (w : UInt64) :
    matrixWord (ofMatrixWord w) = w &&& (0x1ffffffffffff : UInt64) := by
  apply UInt64.toBitVec_inj.mp
  simp only [matrixWord, ofMatrixWord, Nat.toUInt64]
  have h (x : BitVec 49) : (UInt64.ofNat x.toNat).toBitVec = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, UInt64.toNat_ofNat']
  rw [h]
  bv_decide

@[simp] theorem matrixWord_xor (v w : BitVec 49) :
    matrixWord (v ^^^ w) = matrixWord v ^^^ matrixWord w := by
  apply UInt64.toBitVec_inj.mp
  simp [matrixWord, Nat.toUInt64]

private theorem matrixRow_bound (w i : UInt64) : (matrixRow w i).toBitVec < 128 := by
  unfold matrixRow
  bv_decide

theorem matrixRow_eq (w : UInt64) (i : Fin 7) :
    (matrixRow w i.val.toUInt64).toBitVec =
      (packedRows (m := 7) (n := 7) (ofMatrixWord w) i).zeroExtend 64 := by
  revert i
  apply allFin7 <;> simp [matrixRow, packedRows, ofMatrixWord, Nat.toUInt64, UInt64.toBitVec_ofNat'] <;> bv_decide

theorem transposeBit (w : UInt64) (i j : Fin 7) :
    (ofMatrixWord (matrixTranspose w)).getLsbD (7 * i.val + j.val) =
      (ofMatrixWord w).getLsbD (7 * j.val + i.val) := by
  revert i j
  apply allFin7 <;> apply allFin7 <;> simp [ofMatrixWord, matrixTranspose, Fin.val_ofNat] <;> bv_decide

theorem matrixRowSum_bound (w selector : UInt64) :
    (matrixRowSum w selector).toBitVec < 128 := by
  unfold matrixRowSum matrixRow
  bv_decide

private theorem readPackedRows (a b c d e f g : UInt64)
    (ha : a.toBitVec < 128) (hb : b.toBitVec < 128) (hc : c.toBitVec < 128) (hd : d.toBitVec < 128)
    (he : e.toBitVec < 128) (hf : f.toBitVec < 128) (hg : g.toBitVec < 128) (i : Fin 7) :
    matrixRow (a ||| (b <<< 7) ||| (c <<< 14) ||| (d <<< 21) |||
       (e <<< 28) ||| (f <<< 35) ||| (g <<< 42)) i.val.toUInt64 = ([a,b,c,d,e,f,g] : List UInt64)[i.val]! := by
  revert i
  apply allFin7 <;> apply UInt64.toBitVec_inj.mp <;>
    simp [matrixRow,Nat.toUInt64,UInt64.toBitVec_ofNat'] <;> bv_decide

theorem matrixRow_leftProduct (p w : UInt64) (i : Fin 7) :
    matrixRow (matrixLeftProduct p w) i.val.toUInt64 =
      matrixRowSum w (matrixRow p i.val.toUInt64) := by
  unfold matrixLeftProduct
  dsimp only
  rw [readPackedRows _ _ _ _ _ _ _ (matrixRowSum_bound _ _) (matrixRowSum_bound _ _)
    (matrixRowSum_bound _ _) (matrixRowSum_bound _ _) (matrixRowSum_bound _ _)
    (matrixRowSum_bound _ _) (matrixRowSum_bound _ _)]
  revert i
  apply allFin7 <;> simp [matrixRow, Nat.toUInt64, UInt64.toBitVec_ofNat']

private theorem sumBySelector (w r : UInt64) :
    (matrixRowSum w r).toBitVec =
      (xorOfFn (fun j : Fin 7 => if r.toBitVec.getLsbD j.val
        then packedRows (m := 7) (n := 7) (ofMatrixWord w) j else 0)).zeroExtend 64 := by
  simp [matrixRowSum, matrixRow, xorOfFn, packedRows, ofMatrixWord,
    Nat.toUInt64, UInt64.toBitVec_ofNat']
  bv_decide

theorem matrixRowSum_spec (p w : UInt64) (i : Fin 7) :
    (matrixRowSum w (matrixRow p i.val.toUInt64)).toBitVec =
      (packedLeftRow (l := 7) (ofMatrixWord p) (ofMatrixWord w) i).zeroExtend 64 := by
  rw [sumBySelector, matrixRow_eq]
  unfold packedLeftRow
  congr 2
  funext j
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, j.isLt,
    show ∀ k : Fin 7, k.val < 64 from fun k => by have := k.isLt; omega, decide_true, Bool.true_and]
  simp [packedRows,BitVec.getLsbD_extractLsb',j.isLt]

end Lemmata.GF128Rank

end

/-! SmallMatrix -/

@[expose] public section

namespace Lemmata.GF128Rank

open Matrix

theorem matrixTranspose_spec (w : UInt64) :
    matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (matrixTranspose w)) =
      (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).transpose := by
  ext i j
  change (if (ofMatrixWord (matrixTranspose w)).getLsbD (i.val * 7 + j.val)
    then (1 : F₂) else 0) = if (ofMatrixWord w).getLsbD (j.val * 7 + i.val) then 1 else 0
  rw [Nat.mul_comm i.val, Nat.mul_comm j.val, transposeBit]

theorem matrixLeftProduct_spec (p w : UInt64) :
    matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (matrixLeftProduct p w)) =
      matrixOfPacked (m := 7) (n := 7) (ofMatrixWord p) *
        matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w) := by
  have hr (i : Fin 7) : packedRows (m := 7) (n := 7) (ofMatrixWord (matrixLeftProduct p w)) i =
      packedLeftRow (l := 7) (ofMatrixWord p) (ofMatrixWord w) i := by
    have hh := (matrixRow_eq (matrixLeftProduct p w) i).symm.trans
      (congrArg UInt64.toBitVec (matrixRow_leftProduct p w i))
    have h := hh.trans (matrixRowSum_spec p w i)
    apply BitVec.eq_of_toNat_eq
    have h₀ := (packedRows (m := 7) (n := 7) (ofMatrixWord (matrixLeftProduct p w)) i).isLt
    have h₁ := (packedLeftRow (l := 7) (ofMatrixWord p) (ofMatrixWord w) i).isLt
    have h₂ := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at h₂
    omega
  ext i j
  have hj := congrArg (fun M => M i j) (packedRows_eq_matrix (m := 7) (n := 7)
    (word := ofMatrixWord (matrixLeftProduct p w)))
  change rowVector (packedRows (m := 7) (n := 7) (ofMatrixWord (matrixLeftProduct p w)) i) j =
    matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (matrixLeftProduct p w)) i j at hj
  rw [← hj, hr, packedLeftRow_spec]

theorem fastProjectMatrix_spec (p qt w : BitVec 49) :
    ofMatrixWord (fastProjectMatrix (matrixWord p) (matrixWord qt) (matrixWord w)) =
      projectPacked (l := 7) (r := 7) p (ofMatrixWord (matrixTranspose (matrixWord qt))) w := by
  apply matrixOfPacked_injective (m := 7) (n := 7)
  rw [fastProjectMatrix, matrixTranspose_spec, matrixLeftProduct_spec, matrixTranspose_spec,
    matrixLeftProduct_spec, projectPacked_spec, matrixTranspose_spec]
  simp [Matrix.transpose_mul]

theorem rowOfUInt (w : UInt64) (i : Fin 7) :
    (matrixRow w i.val.toUInt64).toBitVec.setWidth 7 =
      packedRows (m := 7) (n := 7) (ofMatrixWord w) i := by
  have hh := congrArg (fun x : BitVec 64 => x.setWidth 7) (matrixRow_eq w i)
  simpa only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 7 ≤ 64),
    BitVec.setWidth_eq] using hh

theorem packedRow_row (w : BitVec 49) (i : Fin 7) :
    rowVector (packedRows (m := 7) (n := 7) w i) = (matrixOfPacked w).row i := by
  funext j
  exact congrArg (fun a : Matrix (Fin 7) (Fin 7) F₂ => a i j) (packedRows_eq_matrix (word := w))

theorem applyWordFast_eq (w : BitVec 49) (x : BitVec 7) : applyWordFast w x = applyWord w x := by
  let u := x.toNat.toUInt64
  let v := matrixTranspose (matrixWord w)
  have hu : matrixRow u 0 = u := by
    apply UInt64.toBitVec_inj.mp
    have hu' : u.toBitVec = x.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [u, Nat.toUInt64, BitVec.toNat_setWidth]
    simp only [matrixRow, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, hu']
    bv_decide
  have hx : packedRows (m := 7) (n := 7) (ofMatrixWord u) 0 = x := by
    apply BitVec.eq_of_toNat_eq
    simpa [packedRows, ofMatrixWord, u, BitVec.toNat_setWidth] using x.isLt
  let R := matrixLeftProduct u v
  have hrw : applyWordFast w x = packedRows (m := 7) (n := 7) (ofMatrixWord R) 0 := by
    have he := matrixRow_leftProduct u v 0
    change matrixRow R 0 = matrixRowSum v (matrixRow u 0) at he
    rw [hu] at he
    rw [applyWordFast, applyTransposedFast, ← he]
    exact rowOfUInt R 0
  apply rowVector_injective
  funext j
  rw [hrw, packedRow_row, matrixLeftProduct_spec, show v = matrixTranspose (matrixWord w) from rfl,
    matrixTranspose_spec, ofMatrixWord_matrixWord]
  have hx' : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord u)).row 0 = rowVector x := by
    rw [← packedRow_row, hx]
  change ((matrixOfPacked (m := 7) (n := 7) (ofMatrixWord u)) *
    (matrixOfPacked (m := 7) (n := 7) w).transpose) 0 j = rowVector (applyWord w x) j
  rw [applyWord, rowVector_packBits, dotSeven_spec, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord u)).row 0 k *
    (matrixOfPacked (m := 7) (n := 7) w).transpose k j = _
  rw [hx', packedRow_row]
  simp [mul_comm]

end Lemmata.GF128Rank

end
