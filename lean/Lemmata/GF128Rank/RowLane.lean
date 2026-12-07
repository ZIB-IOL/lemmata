module

public import Lemmata.GF128Rank.NativeWords
public import Lemmata.GF128Rank.RowBatchRank
public import Lemmata.GF128Rank.RowBatchFast
public meta import Std.Tactic.BVDecide

@[expose] public section

namespace Lemmata.GF128Rank

private def lane (w : UInt64) (i : Fin 8) : BitVec 7 :=
  w.toBitVec.extractLsb' (8 * i.val) 7

private def lowBytes (w : UInt64) : Prop :=
  w &&& 0x8080808080808080 = 0

private theorem packEight_lanes (a b c d e f g h : UInt64) (i : Fin 8) :
    lane (packEight a b c d e f g h) i = (![a,b,c,d,e,f,g,h] i).toBitVec.setWidth 7 := by
  fin_cases i <;> simp [lane,packEight,Fin.val_ofNat] <;> bv_decide

private theorem packEight_low (a b c d e f g h : UInt64) :
    lowBytes (packEight a b c d e f g h) := by
  unfold lowBytes packEight
  bv_decide

private theorem repeatByte_low (a : UInt64) : lowBytes (repeatByte a) := by
  unfold lowBytes repeatByte
  bv_decide

private theorem lowBytes_xor (a b : UInt64) (ha : lowBytes a) (hb : lowBytes b) :
    lowBytes (a ^^^ b) := by
  unfold lowBytes at *
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have ea := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) ha
  have eb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) hb
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_zero, BitVec.getLsbD_zero] at ea eb
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, Bool.and_xor_distrib_right, ea, eb, UInt64.toBitVec_zero, BitVec.getLsbD_zero]
  rfl

private theorem repeatByte_lane (w : UInt64) (i : Fin 8) :
    lane (repeatByte w) i = w.toBitVec.setWidth 7 := by
  fin_cases i <;> simp [lane,repeatByte,Fin.val_ofNat] <;> bv_decide

private theorem lane_xor (a b : UInt64) (i : Fin 8) :
    lane (a ^^^ b) i = lane a i ^^^ lane b i := by
  simp [lane, UInt64.toBitVec_xor, BitVec.extractLsb'_xor]

private theorem laneZeros_bit (w : UInt64) (i : Fin 8) (hw : lowBytes w) :
    (laneZeros w).toBitVec.getLsbD (8 * i.val + 7) = (lane w i == 0) := by
  unfold lowBytes at hw
  fin_cases i <;> simp [laneZeros,lane,Fin.val_ofNat] <;> bv_decide

private theorem packRowLanes_data (choices : List UInt64) (i : Fin 8) (word : UInt64)
    (hi : choices[i.val]? = some word) :
    let rows := packRowLanes choices
    (lane rows.a i = topWordRow word 0 ∧ lane rows.b i = topWordRow word 1 ∧
      lane rows.c i = topWordRow word 2) ∧ lowBytes rows.a ∧ lowBytes rows.b ∧ lowBytes rows.c := by
  unfold packRowLanes
  dsimp only
  constructor
  · rw [packEight_lanes, packEight_lanes, packEight_lanes]
    fin_cases i <;> simp [topWordRow] at hi ⊢
    all_goals simp only [hi, Option.getD_some, and_self]
  · exact ⟨packEight_low _ _ _ _ _ _ _ _, packEight_low _ _ _ _ _ _ _ _, packEight_low _ _ _ _ _ _ _ _⟩

private theorem topWordRow_xor (a b : UInt64) (r : Fin 7) :
    topWordRow (a ^^^ b) r = topWordRow a r ^^^ topWordRow b r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [topWordRow, matrixRow, UInt64.shiftRight_xor, hj, Bool.and_xor_distrib_right]

private theorem bottomRows_zero (w : UInt64) (h : w >>> 21 = 0) :
    bottomRowBasis w = [] := by
  have hh : topWordRow w 3 = 0 ∧ topWordRow w 4 = 0 ∧ topWordRow w 5 = 0 ∧ topWordRow w 6 = 0 := by
    simp [topWordRow,matrixRow,Fin.val_ofNat,Nat.toUInt64]
    bv_decide
  obtain ⟨h3,h4,h5,h6⟩ := hh
  change (buildEchelon [topWordRow w 3,topWordRow w 4,topWordRow w 5,topWordRow w 6]).map Pivot.row = []
  rw [h3,h4,h5,h6]
  rfl

set_option maxHeartbeats 1500000 in
theorem matchRowLanes_has (choices : List UInt64) (start extra : UInt64) (i : Nat)
    (hw : choices[i]? = some extra) (hi : i < 8) (hbottom : (extra >>> 21) = 0)
    (hr : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (start ^^^ extra))).rank ≤ 2) :
    (matchRowLanes (packRowLanes choices) start).toBitVec.getLsbD (8 * i + 7) = true := by
  unfold matchRowLanes
  split
  · change (BitVec.allOnes 64).getLsbD (8 * i + 7) = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true (by omega)
  · rename_i h
    have hs : start >>> 21 = 0 := Classical.byContradiction (fun h' => h (bne_iff_ne.mpr h'))
    let k : Fin 8 := ⟨i,hi⟩
    let rows := packRowLanes choices
    let a := rows.a ^^^ repeatByte (matrixRow start 0)
    let b := rows.b ^^^ repeatByte (matrixRow start 1)
    let c := rows.c ^^^ repeatByte (matrixRow start 2)
    obtain ⟨⟨ha,hb,hc⟩,la,lb,lc⟩ := packRowLanes_data choices k extra hw
    have hla : lowBytes a := lowBytes_xor _ _ la (repeatByte_low _)
    have hlb : lowBytes b := lowBytes_xor _ _ lb (repeatByte_low _)
    have hlc : lowBytes c := lowBytes_xor _ _ lc (repeatByte_low _)
    have ea : lane a k = topWordRow (start ^^^ extra) 0 := by
      rw [lane_xor, ha,repeatByte_lane,topWordRow_xor,BitVec.xor_comm]
      rfl
    have eb : lane b k = topWordRow (start ^^^ extra) 1 := by
      rw [lane_xor, hb,repeatByte_lane,topWordRow_xor,BitVec.xor_comm]
      rfl
    have ec : lane c k = topWordRow (start ^^^ extra) 2 := by
      rw [lane_xor, hc,repeatByte_lane,topWordRow_xor,BitVec.xor_comm]
      rfl
    have hsame (r : Fin 7) (hr : 3 ≤ r.val) :
        topWordRow start r = topWordRow (start ^^^ extra) r :=
      keepBottom start extra hbottom r hr
    have hcase := completionRankConditions start (start ^^^ extra) hsame hr
    unfold completionConditions at hcase
    dsimp only at hcase
    rw [bottomRows_zero start hs] at hcase
    change topWordRow (start ^^^ extra) 0 = 0 ∨ topWordRow (start ^^^ extra) 1 = 0 ∨
      topWordRow (start ^^^ extra) 2 = 0 ∨
      topWordRow (start ^^^ extra) 0 ^^^ topWordRow (start ^^^ extra) 1 = 0 ∨
      topWordRow (start ^^^ extra) 0 ^^^ topWordRow (start ^^^ extra) 2 = 0 ∨
      topWordRow (start ^^^ extra) 1 ^^^ topWordRow (start ^^^ extra) 2 = 0 ∨
      topWordRow (start ^^^ extra) 0 ^^^ topWordRow (start ^^^ extra) 1 ^^^ topWordRow (start ^^^ extra) 2 = 0 at hcase
    change (laneZeros a ||| laneZeros b ||| laneZeros c ||| laneZeros (a ^^^ b) |||
      laneZeros (a ^^^ c) ||| laneZeros (b ^^^ c) ||| laneZeros (a ^^^ b ^^^ c)).toBitVec.getLsbD
        (8 * k.val + 7) = true
    simp only [UInt64.toBitVec_or,BitVec.getLsbD_or,laneZeros_bit _ _ hla,laneZeros_bit _ _ hlb,
      laneZeros_bit _ _ hlc,laneZeros_bit _ _ (lowBytes_xor _ _ hla hlb),
      laneZeros_bit _ _ (lowBytes_xor _ _ hla hlc),
      laneZeros_bit _ _ (lowBytes_xor _ _ hlb hlc),
      laneZeros_bit _ _ (lowBytes_xor _ _ (lowBytes_xor _ _ hla hlb) hlc),
      lane_xor,ea,eb,ec, Bool.or_eq_true, beq_iff_eq]
    tauto

theorem completionFilter_has (choices : List UInt64) (start extra : UInt64) (i : Nat)
    (hw : choices[i]? = some extra) (hi : i < 64) (hbottom : (extra >>> 21) = 0)
    (hr : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (start ^^^ extra))).rank ≤ 2) :
    ((buildCompletionFilter choices).mask start).toBitVec.getLsbD
      (if choices.length ≤ 8 then 8 * i + 7 else i) = true := by
  by_cases h : choices.length ≤ 8
  · have hi' := (List.getElem?_eq_some_iff.mp hw).1
    simpa only [buildCompletionFilter, h, ite_true, CompletionFilter.mask] using
      matchRowLanes_has choices start extra i hw (by omega) hbottom hr
  · simpa only [buildCompletionFilter, h, ite_false, CompletionFilter.mask] using
      fastCompletionMask_has choices start extra i hw hi hbottom hr

end Lemmata.GF128Rank
