module

public import Lemmata.GF128Rank.WordLogCompute
public import Init.Data.Nat.Bitwise.Lemmas
public import Lemmata.GF128Rank.MatrixRankNativeCompute
public import Lemmata.GF128Rank.SmallMatrix
public import Lemmata.GF128Rank.FastAtom
public import Lemmata.GF128Rank.SmallRank
public import Lemmata.GF128Rank.FastRankTwo
public meta import Std.Tactic.BVDecide
public meta import Lemmata.GF128Rank.MatrixRankNativeCompute
public meta import Lemmata.GF128Rank.FastAtomCompute

/-! WordLog -/

@[expose] public section

namespace Lemmata.GF128Rank

private theorem log2_div_pow (n k : Nat) (h : n / 2^k ≠ 0) :
    n.log2 = k + (n / 2^k).log2 := by
  let d := n / 2^k
  have hn : n ≠ 0 := by intro he; simp [he] at h
  have hlo := Nat.log2_self_le (n := d) h
  have hhi := Nat.lt_log2_self (n := d)
  apply (Nat.log2_eq_iff hn).2
  constructor
  · rw [Nat.pow_add, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hlo
  · rw [show k + d.log2 + 1 = k + (d.log2 + 1) by omega, Nat.pow_add, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mp hhi

private theorem wordLogStep_spec (k : UInt64) (f : UInt64 → UInt64)
    (hk : k.toNat + k.toNat ≤ 64)
    (hf : ∀ x : UInt64, x.toNat < 2^k.toNat → (f x).toNat = x.toNat.log2)
    (x : UInt64) (hx : x.toNat < 2^(k.toNat + k.toNat)) :
    (wordLogStep k f x).toNat = x.toNat.log2 := by
  let hi := x >>> k
  have hk' : k.toNat < 64 := by omega
  have hh : hi.toNat = x.toNat / 2^k.toNat := by
    unfold hi
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk', Nat.shiftRight_eq_div_pow]
  have hform : wordLogStep k f x = if hi == 0 then f x else k + f hi := by
    unfold wordLogStep hi
    split <;> simp [*]
  rw [hform]
  by_cases hz : hi = 0
  · have hh0 : x.toNat / 2^k.toNat = 0 := by rw [← hh, hz]; rfl
    have hl := (Nat.div_eq_zero_iff).mp hh0
    simp only [beq_iff_eq, hz, ite_true]
    exact hf x (hl.resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _)))
  · have hn : hi.toNat ≠ 0 := by
      intro he
      exact hz (UInt64.toNat_inj.mp he)
    have hlt : hi.toNat < 2^k.toNat := by
      rw [hh]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rwa [← Nat.pow_add]
    have hlog := hf hi hlt
    have hsmall := (Nat.log2_lt hn).mpr hlt
    have hw : k.toNat + hi.toNat.log2 < 2^64 := by omega
    rw [if_neg (fun h => hz (beq_iff_eq.mp h)), UInt64.toNat_add, hlog, Nat.mod_eq_of_lt hw, hh]
    exact (log2_div_pow _ _ (by rwa [← hh])).symm

private theorem wordLogTwoBits_spec (x : UInt64) (hx : x.toNat < 2^2) :
    (wordLogTwoBits x).toNat = x.toNat.log2 := by
  unfold wordLogTwoBits
  split
  · rename_i h
    change x.toNat < 2 at h
    have hh : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide
  · rename_i h
    change ¬x.toNat < 2 at h
    have hh : x.toNat = 2 ∨ x.toNat = 3 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide

theorem wordLog_toNat (x : UInt64) : (wordLog x).toNat = x.toNat.log2 := by
  unfold wordLog
  exact wordLogStep_spec 32 _ (by decide)
    (fun x hx => wordLogStep_spec 16 _ (by decide)
      (fun x hx => wordLogStep_spec 8 _ (by decide)
        (fun x hx => wordLogStep_spec 4 _ (by decide)
          (fun x hx => wordLogStep_spec 2 _ (by decide) wordLogTwoBits_spec x hx) x hx) x hx) x hx)
    x x.toFin.isLt

end Lemmata.GF128Rank

end

/-! MatrixRankNative -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule Matrix

private theorem toNat_matrixWord (w : BitVec 49) : (matrixWord w).toNat = w.toNat := by
  exact UInt64.toNat_ofNat_of_lt' (by
    change w.toNat < 2 ^ 64
    have := w.isLt
    omega)

private theorem log2_in_range {n : Nat} {w : BitVec n} (hw : w ≠ 0) : w.toNat.log2 < n :=
  (Nat.log2_lt (fun h => hw (BitVec.eq_of_toNat_eq h))).mpr w.isLt

private theorem nativeRowIndex (w : BitVec 49) :
    wordLog (matrixWord w) / 7 = (w.toNat.log2 / 7).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, wordLog_toNat, toNat_matrixWord]
  change w.toNat.log2 / 7 = (UInt64.ofNat (w.toNat.log2 / 7)).toNat
  rw [UInt64.toNat_ofNat_of_lt']
  change w.toNat.log2 / 7 < 2 ^ 64
  have hb := Nat.log2_le_self w.toNat
  have hw := w.isLt
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

private def spreadSeven (x : UInt64) : UInt64 :=
  (x &&& (1 : UInt64)) ||| ((x &&& (2 : UInt64)) <<< 6) ||| ((x &&& (4 : UInt64)) <<< 12) |||
  ((x &&& (8 : UInt64)) <<< 18) ||| ((x &&& (16 : UInt64)) <<< 24) ||| ((x &&& (32 : UInt64)) <<< 30) |||
  ((x &&& (64 : UInt64)) <<< 36)

private theorem spreadSeven_matches :
    ∀ a : Fin 128, spreadSeven a.val.toUInt64 = atomRowStarts[a.val]! := by
  native_decide

private theorem spreadSeven_column (w : UInt64) (j : Fin 7) :
    spreadSeven (matrixRow (matrixTranspose w) j.val.toUInt64) =
      (w >>> j.val.toUInt64) &&& 0x40810204081 := by
  fin_cases j <;> apply UInt64.toBitVec_inj.mp <;>
    simp [spreadSeven, matrixRow, matrixTranspose, Nat.toUInt64, UInt64.toBitVec_ofNat'] <;> bv_decide

private theorem rowNat (w i : UInt64) :
    ((matrixRow w i).toBitVec.setWidth 7).toNat.toUInt64 = matrixRow w i := by
  have hb : (matrixRow w i).toBitVec < 128 := by unfold matrixRow; bv_decide
  change (matrixRow w i).toNat < 128 at hb
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_toBitVec, BitVec.toNat_setWidth, Nat.toUInt64, UInt64.toNat_ofNat']
  omega

private theorem rowLog_table :
    ∀ r : Fin 128, (rowLog r.val.toUInt64).toNat = r.val.log2 := by decide +kernel

private theorem rowLog_toNat (r : UInt64) (hr : r.toNat < 128) :
    (rowLog r).toNat = r.toNat.log2 := by
  simpa only [Nat.toUInt64, UInt64.ofNat_toNat] using rowLog_table ⟨r.toNat,hr⟩

private theorem rowLog_bitVec (r : BitVec 7) :
    rowLog r.toNat.toUInt64 = r.toNat.log2.toUInt64 := by
  have hr : r.toNat < 2 ^ 64 := by have := r.isLt; omega
  have hl : r.toNat.log2 < 2 ^ 64 := (Nat.log2_le_self _).trans_lt hr
  have he : r.toNat.toUInt64.toNat = r.toNat := UInt64.toNat_ofNat_of_lt' hr
  apply UInt64.toNat_inj.mp
  rw [rowLog_toNat _ (he.symm ▸ r.isLt), he, UInt64.toNat_ofNat_of_lt' hl]

private theorem selectPivotRow_spec (w : BitVec 49) :
    ∃ i : Fin 7, selectPivotRow (matrixWord w) = matrixRow (matrixWord w) i.val.toUInt64 ∧
      (w ≠ 0 → selectPivotRow (matrixWord w) ≠ 0) := by
  let u := matrixWord w
  by_cases h0 : matrixRow u 0 = 0
  · by_cases h1 : matrixRow u 1 = 0
    · by_cases h2 : matrixRow u 2 = 0
      · let i : Fin 7 := ⟨w.toNat.log2 / 7, by
            have hi : w.toNat.log2 < 49 := by
              by_cases hs : w = 0
              · subst w; decide
              · exact log2_in_range hs
            omega⟩
        have hrow : selectPivotRow u = matrixRow u i.val.toUInt64 := by
          simp only [selectPivotRow, h0, h1, h2, bne_self_eq_false, Bool.false_eq_true, ite_false]
          exact congrArg (matrixRow u) (nativeRowIndex w)
        refine ⟨i, hrow, fun hw hz => ?_⟩
        have hbit := Nat.testBit_log2 (n := w.toNat) (fun h => hw (BitVec.eq_of_toNat_eq h))
        have h := rowOfUInt u i
        rw [ofMatrixWord_matrixWord] at h
        have hr : (packedRows (m := 7) (n := 7) w i).getLsbD (w.toNat.log2 % 7) = true := by
          simp only [packedRows, BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 7),
            decide_true, Bool.true_and]
          have he : i.val * 7 + w.toNat.log2 % 7 = w.toNat.log2 := by dsimp [i]; omega
          exact he.symm ▸ hbit
        rw [← h, ← hrow, hz] at hr
        simp at hr
      · exact ⟨2, by simp [selectPivotRow, u] at h0 h1 h2 ⊢; simp [h0,h1,h2],
          fun _ => by simpa [selectPivotRow, u, h0, h1, h2] using h2⟩
    · exact ⟨1, by simp [selectPivotRow, u, h0, h1], fun _ => by
        simpa [selectPivotRow, u, h0, h1] using h1⟩
  · exact ⟨0, by simp [selectPivotRow, u, h0], fun _ => by
      simpa [selectPivotRow, u, h0] using h0⟩

private theorem clearMatrixPivot_eq (w : BitVec 49) (hr : pivotRowWord w ≠ 0) :
    clearMatrixPivot w = w ^^^ packedAtomFast (pivotColumnWord w (pivotRowWord w)) (pivotRowWord w) := by
  let r := pivotRowWord w
  let j : Fin 7 := ⟨r.toNat.log2, log2_in_range hr⟩
  let u := matrixWord w
  let row := selectPivotRow u
  let col := matrixRow (matrixTranspose u) j.val.toUInt64
  have hrw : r.toNat.toUInt64 = row := by
    obtain ⟨i, hi, _⟩ := selectPivotRow_spec w
    change ((selectPivotRow u).toBitVec.setWidth 7).toNat.toUInt64 = selectPivotRow u
    rw [hi]
    exact rowNat _ _
  have hj : rowLog row = j.val.toUInt64 := by rw [← hrw, rowLog_bitVec]
  have hc : (pivotColumnWord w r).toNat.toUInt64 = col := by
    unfold pivotColumnWord
    rw [hrw, hj, rowNat]
  have hs : atomRowStarts[(pivotColumnWord w r).toNat]! = (u >>> j.val.toUInt64) &&& 0x40810204081 := by
    have hspread := spreadSeven_matches (pivotColumnWord w r).toFin
    change spreadSeven (pivotColumnWord w r).toNat.toUInt64 = atomRowStarts[(pivotColumnWord w r).toNat]! at hspread
    rw [← hspread, hc]
    exact spreadSeven_column u j
  unfold clearMatrixPivot clearPivotWord clearSelectedRow packedAtomFast
  change ofMatrixWord (u ^^^ ((u >>> rowLog row) &&& 0x40810204081) * row) = _
  rw [hj, ← hs, ← hrw]
  change (u.toBitVec ^^^ _).setWidth 49 = _
  rw [BitVec.setWidth_xor]
  exact congrArg (· ^^^ _) (ofMatrixWord_matrixWord w)

private theorem matrixRankStep_data (w : BitVec 49) (hw : w ≠ 0) :
    (matrixOfPacked (m := 7) (n := 7) (clearMatrixPivot w)).rank + 1 =
      (matrixOfPacked (m := 7) (n := 7) w).rank ∧
    rowSpan (List.ofFn (packedRows (m := 7) (n := 7) w)) =
      rowSpan (pivotRowWord w :: List.ofFn (packedRows (m := 7) (n := 7) (clearMatrixPivot w))) := by
  obtain ⟨i, hi, hn⟩ := selectPivotRow_spec w
  let r := pivotRowWord w
  have hrw : r = packedRows (m := 7) (n := 7) w i := by
    unfold r pivotRowWord
    rw [hi, rowOfUInt, ofMatrixWord_matrixWord]
  have hr0 : r ≠ 0 := by
    intro hz
    have hh := congrArg (fun r : BitVec 7 => r.toNat.toUInt64) hz
    change ((selectPivotRow (matrixWord w)).toBitVec.setWidth 7).toNat.toUInt64 = 0 at hh
    rw [hi, rowNat, ← hi] at hh
    exact hn hw hh
  let j : Fin 7 := ⟨r.toNat.log2, log2_in_range hr0⟩
  let A := matrixOfPacked (m := 7) (n := 7) w
  let B := matrixOfPacked (m := 7) (n := 7) (clearMatrixPivot w)
  have hc : rowVector (pivotColumnWord w r) = A.transpose.row j := by
    unfold pivotColumnWord
    have hj : rowLog r.toNat.toUInt64 = j.val.toUInt64 := rowLog_bitVec r
    rw [hj, rowOfUInt, packedRow_row, matrixTranspose_spec, ofMatrixWord_matrixWord]
  have hrow : rowVector r = A.row i := hrw ▸ packedRow_row w i
  have hrj : A i j = 1 := by
    change A.row i j = 1
    rw [← hrow]
    exact if_pos (Nat.testBit_log2 (fun h => hr0 (BitVec.eq_of_toNat_eq h)))
  have hb (k : Fin 7) : B.row k = A.row k + A k j • A.row i := by
    ext v
    change B k v = A k v + A k j * A i v
    unfold B
    rw [clearMatrixPivot_eq w hr0]
    rw [matrixOfPacked_xor, packedAtomFast_eq]
    change A k v + matrixOfPacked (m := 7) (n := 7) (packedAtom (pivotColumnWord w r) r) k v = _
    congr 1
    have he := packedAtom_matrix (pivotColumnWord w r) r k v
    rw [packedOperator_matrix] at he
    change matrixOfPacked (m := 7) (n := 7) _ k v = _ at he
    rw [he, hc, hrow]
    rfl
  let U := span F₂ (Set.range A.row)
  let V := span F₂ (Set.range B.row)
  have hrU : A.row i ∈ U := subset_span ⟨i,rfl⟩
  have hVU : V ≤ U := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    rw [hb]
    exact add_mem (subset_span ⟨k,rfl⟩) (smul_mem _ _ hrU)
  have hU : V ⊔ F₂ ∙ A.row i = U := by
    apply le_antisymm (sup_le hVU ((span_singleton_le_iff_mem _ _).mpr hrU))
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    have hh : A.row k = B.row k - A k j • A.row i := by
      rw [hb, add_sub_cancel_right]
    rw [hh]
    exact sub_mem (mem_sup_left (subset_span ⟨k,rfl⟩))
      (mem_sup_right (smul_mem _ _ (subset_span (by simp))))
  have hrV : A.row i ∉ V := by
    intro hm
    let eval : (Fin 7 → F₂) →ₗ[F₂] F₂ := LinearMap.proj j
    have hker : V ≤ LinearMap.ker eval := by
      apply span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [hb]
      change A k j + A k j * A i j = 0
      rw [hrj, mul_one]
      exact CharTwo.add_self_eq_zero _
    have hz := LinearMap.mem_ker.mp (hker hm)
    change A i j = 0 at hz
    exact (by decide : (1 : F₂) ≠ 0) (hrj.symm.trans hz)
  constructor
  · change B.rank + 1 = A.rank
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    change finrank F₂ V + 1 = finrank F₂ U
    rw [← hU, finrank_sup_span_singleton hrV]
  · rw [packedRowSpan, rowSpan_cons, packedRowSpan]
    change U = F₂ ∙ rowVector r ⊔ V
    rw [hrow, sup_comm]
    exact hU.symm

private theorem matrixRankStep (w : BitVec 49) (hw : w ≠ 0) :
    (matrixOfPacked (m := 7) (n := 7) (clearMatrixPivot w)).rank + 1 =
      (matrixOfPacked (m := 7) (n := 7) w).rank :=
  (matrixRankStep_data w hw).1

theorem matrixRankFuel_eq (w : BitVec 49) (n : Nat) :
    matrixRankFuel w n = min n (matrixOfPacked (m := 7) (n := 7) w).rank := by
  induction n generalizing w with
  | zero => simp [matrixRankFuel]
  | succ n ih =>
    by_cases hw : w = 0
    · subst w
      rw [matrixRankFuel, matrixOfPacked_zero (m := 7) (n := 7)]
      simp
    · have hstep := matrixRankStep w hw
      have hne : ¬ (w == 0) = true := fun h => hw (beq_iff_eq.mp h)
      rw [matrixRankFuel, if_neg hne, ih]
      omega

theorem clearPivotWord_lt (w : UInt64) (hw : w.toNat < 2 ^ 49) :
    (clearPivotWord w).toNat < 2 ^ 49 := by
  let row := selectPivotRow w
  let starts := (w >>> rowLog row) &&& (0x40810204081 : UInt64)
  have matrixRow_lt (i : UInt64) : (matrixRow w i).toNat < 128 := by
    unfold matrixRow
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hrow : row.toNat < 128 := by
    unfold row selectPivotRow
    dsimp only
    split
    · exact matrixRow_lt 0
    · split
      · exact matrixRow_lt 1
      · split
        · exact matrixRow_lt 2
        · exact matrixRow_lt _
  have hstart : starts.toNat ≤ 0x40810204081 := by
    unfold starts
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  unfold clearPivotWord clearSelectedRow
  change (w ^^^ starts * row).toNat < _
  rw [UInt64.toNat_xor]
  apply Nat.xor_lt_two_pow hw
  rw [UInt64.toNat_mul]
  exact (Nat.mod_le _ _).trans_lt ((Nat.mul_le_mul hstart (by omega : row.toNat ≤ 127)).trans_lt (by decide))

theorem matrixWord_full (w : UInt64) (hw : w.toNat < 2 ^ 49) :
    matrixWord (ofMatrixWord w) = w := by
  apply UInt64.toNat_inj.mp
  rw [toNat_matrixWord]
  change w.toBitVec.toNat % 2^49 = w.toNat
  rw [UInt64.toNat_toBitVec, Nat.mod_eq_of_lt hw]

theorem matrixRankStep_word (w : UInt64) (ht : w.toNat < 2 ^ 49) (hw : w ≠ 0) :
    (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (clearPivotWord w))).rank + 1 =
      (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank := by
  have hn : ofMatrixWord w ≠ 0 := by
    intro hz
    have hh := congrArg matrixWord hz
    rw [matrixWord_full w ht] at hh
    exact hw hh
  simpa only [clearMatrixPivot, matrixWord_full w ht] using matrixRankStep (ofMatrixWord w) hn

theorem rankOfWord_zero_iff (w : UInt64) (ht : w.toNat < 2 ^ 49) :
    (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank = 0 ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    have hs := matrixRankStep_word w ht hw
    omega
  · rintro rfl
    change (matrixOfPacked (m := 7) (n := 7) (0#49)).rank = 0
    have hh : matrixOfPacked (m := 7) (n := 7) (0#49) =
        (0 : Matrix (Fin 7) (Fin 7) F₂) := matrixOfPacked_zero
    rw [hh, Matrix.rank_zero]

theorem pivotRowOfWord_nonzero (w : UInt64) (ht : w.toNat < 2 ^ 49) (hw : w ≠ 0) :
    (selectPivotRow w).toBitVec.setWidth 7 ≠ 0 := by
  let v := ofMatrixWord w
  have hv : v ≠ 0 := by
    intro he
    have hh := congrArg matrixWord he
    rw [matrixWord_full w ht] at hh
    exact hw hh
  obtain ⟨i, hi, hnonzero⟩ := selectPivotRow_spec v
  have he : matrixWord v = w := matrixWord_full w ht
  rw [he] at hi hnonzero
  intro hz
  have hh := congrArg (fun r : BitVec 7 => r.toNat.toUInt64) hz
  change ((selectPivotRow w).toBitVec.setWidth 7).toNat.toUInt64 = 0 at hh
  rw [hi, rowNat, ← hi] at hh
  exact hnonzero hv hh

theorem clearPivotWord_rowSpan (w : UInt64) (ht : w.toNat < 2 ^ 49) (hw : w ≠ 0) :
    rowSpan (List.ofFn (packedRows (m := 7) (n := 7) (ofMatrixWord w))) =
      rowSpan ((selectPivotRow w).toBitVec.setWidth 7 ::
        List.ofFn (packedRows (m := 7) (n := 7) (ofMatrixWord (clearPivotWord w)))) := by
  have hn : ofMatrixWord w ≠ 0 := by
    intro h
    have hh := congrArg matrixWord h
    rw [matrixWord_full w ht] at hh
    exact hw hh
  simpa only [clearMatrixPivot, pivotRowWord, matrixWord_full w ht] using
    (matrixRankStep_data (ofMatrixWord w) hn).2


theorem matrixRankTwoWord_iff (w : UInt64) (hw : w.toNat < 2 ^ 49) :
    matrixRankTwoWord w = true ↔ (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank ≤ 2 := by
  by_cases hz : w = 0
  · have hzero := (rankOfWord_zero_iff _ hw).mpr hz
    rw [hz] at hzero
    simp only [matrixRankTwoWord, beq_iff_eq, hz, ite_true, hzero, Nat.zero_le]
  · have hstep := matrixRankStep_word w hw hz
    have hc := clearPivotWord_lt w hw
    by_cases hz' : clearPivotWord w = 0
    · have hzero := (rankOfWord_zero_iff _ hc).mpr hz'
      simp only [matrixRankTwoWord, beq_iff_eq, hz, ite_false, hz', beq_self_eq_true, Bool.true_or,
        true_iff]
      omega
    · have hnext := matrixRankStep_word (clearPivotWord w) hc hz'
      have hzero := rankOfWord_zero_iff _ (clearPivotWord_lt _ hc)
      have hb : (clearPivotWord w == 0) = false := beq_eq_false_iff_ne.mpr hz'
      simp only [matrixRankTwoWord, beq_iff_eq, hz, ite_false, hb, Bool.false_or]
      rw [← hzero]
      omega

private theorem word_nonzero_of_packed (w : UInt64) (ht : w.toNat < 2 ^ 49) (h : w ≠ 0) :
    ofMatrixWord w ≠ 0 := by
  intro hz
  have hh := congrArg matrixWord hz
  rw [matrixWord_full w ht] at hh
  exact h hh

private theorem matrixRankWordLoop_eq (w : UInt64) (hw : w.toNat < 2 ^ 49)
    (count fuel : Nat) :
    matrixRankWordLoop w count fuel = count + matrixRankFuel (ofMatrixWord w) fuel := by
  induction fuel generalizing w count with
  | zero => simp [matrixRankWordLoop, matrixRankFuel]
  | succ n ih =>
    by_cases hz : w = 0
    · subst w
      have h : ofMatrixWord 0 = 0 := rfl
      simp only [matrixRankWordLoop, matrixRankFuel, beq_self_eq_true, h, ite_true, Nat.add_zero]
    · have hnot : ¬ (w == 0) = true := fun h => hz (beq_iff_eq.mp h)
      have hnot' : ¬ (ofMatrixWord w == 0) = true := fun h =>
        word_nonzero_of_packed w hw hz (beq_iff_eq.mp h)
      rw [matrixRankWordLoop, if_neg hnot, ih (clearPivotWord w) (clearPivotWord_lt w hw),
        matrixRankFuel, if_neg hnot', clearMatrixPivot, matrixWord_full w hw]
      omega

theorem matrixRankNative_eq (w : BitVec 49) : matrixRankNative w = packedRankRows w := by
  have hw : (matrixWord w).toNat < 2^49 := by rw [toNat_matrixWord]; exact w.isLt
  rw [matrixRankNative, matrixRankWordLoop_eq _ hw, Nat.zero_add, ofMatrixWord_matrixWord,
    matrixRankFuel_eq, packedRankRows_eq, packedExactRank_spec]
  exact Nat.min_eq_right (Matrix.rank_le_card_width _ |>.trans_eq (Fintype.card_fin 7))

theorem matrixRankTwoExactly_eq (w : BitVec 49) :
    matrixRankTwoExactly w = packedRankTwoExactlyFast w := by
  let word := matrixWord w
  have hw : word.toNat < 2 ^ 49 := by unfold word; rw [toNat_matrixWord]; exact w.isLt
  have he : ofMatrixWord word = w := ofMatrixWord_matrixWord w
  have hRank : (packedExactRank w) = (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord word)).rank := by
    rw [he, packedExactRank_spec]
  rw [packedRankTwoExactlyFast_eq]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, hRank]
  unfold matrixRankTwoExactly
  change (if word == 0 then false else
    let next := clearPivotWord word
    next != 0 && clearPivotWord next == 0) = true ↔ _
  by_cases hz : word = 0
  · have hh := (rankOfWord_zero_iff word hw).mpr hz
    simp [hz] at hh
    simp [hz,hh]
  · have hs := matrixRankStep_word word hw hz
    have hc := clearPivotWord_lt word hw
    by_cases hz' : clearPivotWord word = 0
    · have hh := (rankOfWord_zero_iff _ hc).mpr hz'
      have hR : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord word)).rank = 1 := by omega
      simp [hz,hz',hR]
    · have hs' := matrixRankStep_word _ hc hz'
      have hzero := rankOfWord_zero_iff _ (clearPivotWord_lt _ hc)
      have hb : (clearPivotWord word != 0) = true := bne_iff_ne.mpr hz'
      simp only [beq_iff_eq, hz, ite_false, hb, Bool.true_and]
      rw [← hzero]
      omega

end Lemmata.GF128Rank

end
