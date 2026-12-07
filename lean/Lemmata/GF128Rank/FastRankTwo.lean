module

public import Lemmata.GF128Rank.FastRankTwoCompute
public import Lemmata.GF128Rank.SmallRank

@[expose] public section

namespace Lemmata.GF128Rank

private def smallBasis (a b : UInt64) : List (BitVec 7) :=
  if a = 0 then [] else if b = 0 then [a.toBitVec.setWidth 7]
  else [b.toBitVec.setWidth 7, a.toBitVec.setWidth 7]

private def uintRows (word : UInt64) : Nat → List (BitVec 7)
  | 0 => []
  | n+1 => word.toBitVec.setWidth 7 :: uintRows (word >>> (7 : UInt64)) n

private theorem toSeven_injective_small {a b : UInt64} (ha : a.toNat < 128) (hb : b.toNat < 128) :
    a.toBitVec.setWidth 7 = b.toBitVec.setWidth 7 ↔ a = b := by
  constructor
  · intro h
    apply UInt64.toNat_inj.mp
    have hh := congrArg BitVec.toNat h
    change a.toNat % 128 = b.toNat % 128 at hh
    rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hh
  · rintro rfl
    rfl

private theorem smallMask_bound (w : UInt64) : (w &&& 127).toNat < 128 := by
  have hh : (w &&& 127).toNat ≤ (127 : UInt64).toNat := by
    exact Nat.and_le_right
  exact Nat.lt_of_le_of_lt hh (by decide)

private theorem smallMask_low (w : UInt64) :
    (w &&& 127).toBitVec.setWidth 7 = w.toBitVec.setWidth 7 := by
  rw [UInt64.toBitVec_and,BitVec.setWidth_and]
  exact BitVec.and_allOnes

private theorem smallXor_bound {a b : UInt64} (ha : a.toNat < 128) (hb : b.toNat < 128) :
    (a ^^^ b).toNat < 128 := by
  exact Nat.xor_lt_two_pow (n := 7) ha hb

private theorem smallXor_low (a b : UInt64) :
    (a ^^^ b).toBitVec.setWidth 7 = a.toBitVec.setWidth 7 ^^^ b.toBitVec.setWidth 7 := by
  rw [UInt64.toBitVec_xor,BitVec.setWidth_xor]

private theorem spanSmallBasis_contains (a b x : UInt64)
    (ha : a.toNat < 128) (hb : b.toNat < 128) (hx : x.toNat < 128)
    (hz : a = 0 → b = 0) :
    (spanWords (smallBasis a b)).contains (x.toBitVec.setWidth 7) =
      (x == 0 || x == a || x == b || x == a ^^^ b) := by
  let x' := x.toBitVec.setWidth 7
  have he (y : UInt64) (hy : y.toNat < 128) : x' = y.toBitVec.setWidth 7 ↔ x = y :=
    toSeven_injective_small hx hy
  have h0 : x' = (0 : BitVec 7) ↔ x = 0 := he 0 (by decide)
  have h1 := he a ha
  have h2 := he b hb
  have h3 := he (a ^^^ b) (smallXor_bound ha hb)
  rw [smallXor_low] at h3
  have hmem : (spanWords (smallBasis a b)).contains x' =
      (x == 0 || x == a || x == b || x == a ^^^ b) := by
    apply Bool.eq_iff_iff.mpr
    by_cases hA : a = 0
    · have hB := hz hA
      subst a
      subst b
      simpa [smallBasis,spanWords] using h0
    · by_cases hB : b = 0
      · subst b
        simp only [smallBasis,hA,ite_false,ite_true,spanWords,List.singleton_append,List.map_cons,List.map_nil,
          BitVec.xor_zero,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
          Bool.or_eq_true,beq_iff_eq,UInt64.xor_zero]
        change (x' = (0 : BitVec 7) ∨ x' = a.toBitVec.setWidth 7 ^^^ 0#7) ↔ _
        rw [BitVec.xor_zero,h0,h1]
        tauto
      · simp only [smallBasis,hA,hB,ite_false,spanWords,List.singleton_append,List.map_cons,List.map_nil,
          List.nil_append,List.cons_append,BitVec.xor_zero,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,
          or_false,Bool.or_eq_true,beq_iff_eq]
        change (x' = (0 : BitVec 7) ∨ x' = a.toBitVec.setWidth 7 ^^^ 0#7 ∨
          x' = b.toBitVec.setWidth 7 ^^^ 0#7 ∨
          x' = b.toBitVec.setWidth 7 ^^^ (a.toBitVec.setWidth 7 ^^^ 0#7)) ↔ _
        rw [BitVec.xor_zero,BitVec.xor_zero, h0,h1,h2,
          BitVec.xor_comm (b.toBitVec.setWidth 7) (a.toBitVec.setWidth 7), h3]
        tauto
  exact hmem

set_option maxHeartbeats 0 in
private theorem rankTwoUIntLoop_eq (n : Nat) (a b w : UInt64)
    (ha : a.toNat < 128) (hb : b.toNat < 128) (hz : a = 0 → b = 0) :
    rankTwoUIntLoop a b w n =
      checkSmallRowRank (spanWords (smallBasis a b)) (2 - (smallBasis a b).length) (uintRows w n) := by
  induction n generalizing a b w with
  | zero => rfl
  | succ n ih =>
    let x := w &&& 127
    let x' := x.toBitVec.setWidth 7
    have hx : x.toNat < 128 := smallMask_bound w
    have hmem := spanSmallBasis_contains a b x ha hb hx hz
    rw [rankTwoUIntLoop,uintRows]
    change (if (x == 0 || x == a || x == b || x == a ^^^ b) then _ else _) = _
    rw [← hmem, ← smallMask_low w]
    change _ = checkSmallRowRank _ _ (x' :: _)
    rw [checkSmallRowRank.eq_def]
    dsimp only
    by_cases hm : (spanWords (smallBasis a b)).contains x' = true
    · rw [if_pos hm,if_pos hm]
      exact ih _ _ _ ha hb hz
    · rw [if_neg hm,if_neg hm]
      have hxn : x ≠ 0 := by
        intro h
        apply hm
        rw [hmem,h]
        rfl
      by_cases hA : a = 0
      · have hB := hz hA
        subst a
        subst b
        simpa [smallBasis,hxn,spanWords] using ih x 0 (w >>> (7 : UInt64)) hx (by decide) (by simp)
      · by_cases hB : b = 0
        · subst b
          simpa [smallBasis,hA,hxn,spanWords] using ih a x (w >>> (7 : UInt64)) ha hx (fun h => False.elim (hA h))
        · simp [smallBasis,hA,hB]

private def smallBasisThree (a b c : UInt64) : List (BitVec 7) :=
  if c = 0 then smallBasis a b else c.toBitVec.setWidth 7 :: smallBasis a b

private theorem spanSmallBasisThree_contains (a b c x : UInt64)
    (ha : a.toNat < 128) (hb : b.toNat < 128) (hc : c.toNat < 128)
    (hx : x.toNat < 128) (hz : a = 0 → b = 0) :
    (spanWords (smallBasisThree a b c)).contains (x.toBitVec.setWidth 7) =
      ((x == 0 || x == a || x == b || x == a ^^^ b) ||
        (x ^^^ c == 0 || x ^^^ c == a || x ^^^ c == b || x ^^^ c == a ^^^ b)) := by
  rw [← spanSmallBasis_contains a b x ha hb hx hz,
    ← spanSmallBasis_contains a b (x ^^^ c) ha hb (smallXor_bound hx hc) hz]
  by_cases h : c = 0
  · simp [smallBasisThree, h]
  · apply Bool.eq_iff_iff.mpr
    simp only [smallBasisThree, h, ite_false, spanWords, List.contains_iff_mem,
      List.mem_append, List.mem_map, Bool.or_eq_true, smallXor_low]
    have he (y : BitVec 7) : c.toBitVec.setWidth 7 ^^^ y = x.toBitVec.setWidth 7 ↔
        y = x.toBitVec.setWidth 7 ^^^ c.toBitVec.setWidth 7 := by
      constructor
      · intro hh
        rw [← hh, BitVec.xor_comm (c.toBitVec.setWidth 7) y, BitVec.xor_assoc,
          BitVec.xor_self, BitVec.xor_zero]
      · intro hh
        rw [hh, BitVec.xor_comm (x.toBitVec.setWidth 7) (c.toBitVec.setWidth 7),
          ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    simp only [he, exists_eq_right]

set_option maxHeartbeats 0 in
private theorem rankThreeUIntLoop_eq (n : Nat) (a b c w : UInt64)
    (ha : a.toNat < 128) (hb : b.toNat < 128) (hc : c.toNat < 128)
    (hz : a = 0 → b = 0) (hy : b = 0 → c = 0) :
    rankThreeUIntLoop a b c w n =
      checkSmallRowRank (spanWords (smallBasisThree a b c))
        (3 - (smallBasisThree a b c).length) (uintRows w n) := by
  induction n generalizing a b c w with
  | zero => rfl
  | succ n ih =>
    let x := w &&& 127
    let x' := x.toBitVec.setWidth 7
    have hx : x.toNat < 128 := smallMask_bound w
    have hmem := spanSmallBasisThree_contains a b c x ha hb hc hx hz
    rw [rankThreeUIntLoop,uintRows]
    change (if (x == 0 || x == a || x == b || x == a ^^^ b) ||
        (x ^^^ c == 0 || x ^^^ c == a || x ^^^ c == b || x ^^^ c == a ^^^ b)
      then _ else _) = _
    rw [← hmem, ← smallMask_low w]
    change _ = checkSmallRowRank _ _ (x' :: _)
    rw [checkSmallRowRank.eq_def]
    dsimp only
    by_cases hm : (spanWords (smallBasisThree a b c)).contains x' = true
    · rw [if_pos hm,if_pos hm]
      exact ih _ _ _ _ ha hb hc hz hy
    · rw [if_neg hm,if_neg hm]
      have hxn : x ≠ 0 := by
        intro h
        apply hm
        rw [hmem,h]
        rfl
      by_cases hA : a = 0
      · have hbz := hz hA
        have hcz := hy hbz
        subst a
        subst b
        subst c
        simpa [smallBasisThree,smallBasis,hxn,spanWords] using
          ih x 0 0 (w >>> (7 : UInt64)) hx (by decide) (by decide) (by simp) (by simp)
      · by_cases hB : b = 0
        · have hcz := hy hB
          subst b
          subst c
          simpa [smallBasisThree,smallBasis,hA,hxn,spanWords] using
            ih a x 0 (w >>> (7 : UInt64)) ha hx (by decide)
              (fun h => False.elim (hA h)) (by simp)
        · by_cases hC : c = 0
          · subst c
            simpa [smallBasisThree,smallBasis,hA,hB,hxn,spanWords] using
              ih a b x (w >>> (7 : UInt64)) ha hb hx hz (fun h => False.elim (hB h))
          · simp [smallBasisThree,smallBasis,hA,hB,hC]

private theorem uintRows_seven (w : BitVec 49) :
    uintRows w.toNat.toUInt64 7 = List.ofFn (packedRows (m := 7) (n := 7) w) := by
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,
    List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  let w64 : BitVec 64 := w.setWidth 64
  have hw : w.toNat.toUInt64.toBitVec = w64 := by
    apply BitVec.eq_of_toNat_eq
    simp [w64,BitVec.toNat_setWidth,UInt64.toNat_ofNat]
  simp only [uintRows,UInt64.toBitVec_shiftRight,hw,Function.comp_apply,packedRows]
  congr 1 <;> (try rfl)
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
    congr 1
    omega

theorem packedRankTwoFast_eq (w : BitVec 49) :
    packedRankTwoFast w = packedSmallRank 2 w := by
  rw [packedRankTwoFast,rankTwoUIntLoop_eq _ _ _ _ (by decide) (by decide) (by simp),
    uintRows_seven]
  rfl

theorem packedRankThreeFast_eq (w : BitVec 49) :
    packedRankThreeFast w = packedSmallRank 3 w := by
  rw [packedRankThreeFast,rankThreeUIntLoop_eq _ _ _ _ _
    (by decide) (by decide) (by decide) (by simp) (by simp), uintRows_seven]
  rfl

theorem packedRankTwoExactlyFast_eq (w : BitVec 49) :
    packedRankTwoExactlyFast w = (packedExactRank w == 2) := by
  apply Bool.eq_iff_iff.mpr
  rw [packedRankTwoExactlyFast, Bool.and_eq_true, packedRankTwoFast_eq,packedRankRows_eq,
    packedSmallRank_iff,packedExactRank_spec,finrank_packedOperator,beq_iff_eq]
  exact ⟨And.right, fun h => ⟨h.le,h⟩⟩

end Lemmata.GF128Rank
