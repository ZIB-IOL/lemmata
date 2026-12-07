module

public import Lemmata.GF128Rank.RowBatchCompute
public import Lemmata.GF128Rank.SmallMatrix
public meta import Std.Tactic.BVDecide
public import Lemmata.GF128Rank.RowBatchRank
public import Lemmata.GF128Rank.MatrixRankNative

/-! RowBatchTable -/

@[expose] public section

namespace Lemmata.GF128Rank

set_option maxHeartbeats 1000000

private def tableBit (table : CompletionTable) (k i : Nat) : Bool :=
  table[k]!.toBitVec.getLsbD i

private theorem completionKey_lt (word : UInt64) {selector : Nat} (hs : selector < 8) :
    completionKey word selector < 1024 := by
  have hb := matrixRowSum_bound word selector.toUInt64
  change (matrixRowSum word selector.toUInt64).toNat < 128 at hb
  unfold completionKey
  omega

@[simp] private theorem completionInsert_size (table : CompletionTable) (word : UInt64)
    (i selector : Nat) : (completionInsert table word i selector).size = table.size := by
  simp [completionInsert]

private theorem tableBit_insert_preserve (table : CompletionTable) (word : UInt64)
    (i selector k j : Nat) (h : tableBit table k j = true) :
    tableBit (completionInsert table word i selector) k j = true := by
  simp only [completionInsert, tableBit] at *
  by_cases he : completionKey word selector = k
  · subst k
    by_cases hk : completionKey word selector < table.size
    · rw [Array.getElem!_set!_self _ _ _ hk]
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, h, Bool.true_or]
    · have hsize := completionInsert_size table word i selector
      unfold completionInsert at hsize
      rw [getElem!_neg _ _ (by rw [hsize]; exact hk)]
      rw [getElem!_neg table _ hk] at h
      exact h
  · rwa [Array.getElem!_set!_ne _ _ _ _ he]

private theorem tableBit_insert (table : CompletionTable) (word : UInt64) (i selector : Nat)
    (hi : i < 64) (hk : completionKey word selector < table.size) :
    tableBit (completionInsert table word i selector) (completionKey word selector) i = true := by
  simp only [tableBit, completionInsert]
  rw [Array.getElem!_set!_self _ _ _ hk]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true]
  right
  have hu : i.toUInt64.toBitVec.toNat = i := UInt64.toNat_ofNat_of_lt' (by change i < 2 ^ 64; omega)
  simp [UInt64.toBitVec_shiftLeft, hu, Nat.mod_eq_of_lt hi, hi]

private theorem foldl_preserves {α : Type} (f : CompletionTable → α → CompletionTable)
    (P : CompletionTable → Prop) (h : ∀ t a, P t → P (f t a))
    (xs : List α) (t : CompletionTable) (ht : P t) : P (xs.foldl f t) := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a xs ih => exact ih _ (h _ _ ht)

private theorem foldl_get {α : Type} (f : CompletionTable → α → CompletionTable)
    (P : CompletionTable → Prop) (h : ∀ t a, P t → P (f t a))
    (I : CompletionTable → Prop) (hI : ∀ t a, I t → I (f t a))
    (xs : List α) (t : CompletionTable) (a : α) (ha : a ∈ xs)
    (ht : I t) (ha' : ∀ t, I t → P (f t a)) : P (xs.foldl f t) := by
  induction xs generalizing t with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa only [List.foldl_cons] using foldl_preserves f P h xs (f t a) (ha' t ht)
    · exact ih _ ha (hI _ _ ht)

theorem completionTable_has (choices : List UInt64) (word : UInt64) (i selector : Nat)
    (hw : choices[i]? = some word) (hi : i < 64) (hs : 1 ≤ selector) (hs' : selector < 8) :
    (completionTable choices)[completionKey word selector]!.toBitVec.getLsbD i = true := by
  let P := fun t => tableBit t (completionKey word selector) i = true
  let I := fun t : CompletionTable => t.size = 1024
  let selectors := List.range' 1 7
  have hsize (t : CompletionTable) (w : UInt64) (j m : Nat) (ht : I t) :
      I (completionInsert t w j m) := by simpa [I] using ht
  have hP (t : CompletionTable) (w : UInt64) (j m : Nat) (ht : P t) :
      P (completionInsert t w j m) :=
    tableBit_insert_preserve t w j m _ _ ht
  let step (w : UInt64) (j : Nat) (t : CompletionTable) (m : Nat) :=
    completionInsert t w j m
  let outer (t : CompletionTable) (entry : UInt64 × Nat) :=
    selectors.foldl (step entry.1 entry.2) t
  have preserveP (t : CompletionTable) (entry : UInt64 × Nat) (ht : P t) : P (outer t entry) :=
    foldl_preserves (step entry.1 entry.2) P (fun t m => hP t entry.1 entry.2 m) selectors t ht
  have preserveI (t : CompletionTable) (entry : UInt64 × Nat) (ht : I t) : I (outer t entry) :=
    foldl_preserves (step entry.1 entry.2) I (fun t m => hsize t entry.1 entry.2 m) selectors t ht
  have memSelectors : selector ∈ selectors := by simp [selectors]; omega
  have insert (t : CompletionTable) (ht : I t) : P (outer t (word,i)) := by
    refine foldl_get (step word i) P (fun t m => hP t word i m) I
      (fun t m => hsize t word i m) selectors t selector memSelectors ht ?_
    intro u hu
    exact tableBit_insert u word i selector hi (hu.symm ▸ completionKey_lt word hs')
  exact foldl_get outer P preserveP I preserveI choices.zipIdx (Array.replicate 1024 0)
    (word, i) (List.mem_zipIdx_iff_getElem?.mpr hw) (by simp [I]) insert

end Lemmata.GF128Rank

end

/-! RowBatch -/

@[expose] public section

namespace Lemmata.GF128Rank

private theorem completionMatches_has (table : CompletionTable) (bottom : List (BitVec 7))
    (start : UInt64) (selector i : Nat) (r : BitVec 7) (hr : r ∈ bottom)
    (ht : (table[128 * selector + (matrixRowSum start selector.toUInt64 ^^^ r.toNat.toUInt64).toNat]!).toBitVec.getLsbD i = true) :
    (completionMatches table bottom start selector).toBitVec.getLsbD i = true := by
  let value := fun r : BitVec 7 =>
    table[128 * selector + (matrixRowSum start selector.toUInt64 ^^^ r.toNat.toUInt64).toNat]!
  let contains := fun w : UInt64 => w.toBitVec.getLsbD i = true
  have preserve (xs : List (BitVec 7)) (w : UInt64) (hw : contains w) :
      contains (xs.foldl (fun w r => w ||| value r) w) := by
    induction xs generalizing w with
    | nil => exact hw
    | cons a xs ih =>
      apply ih
      change ((w ||| value a).toBitVec.getLsbD i) = true
      change w.toBitVec.getLsbD i = true at hw
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, hw, Bool.true_or]
  change contains (bottom.foldl (fun w r => w ||| value r) 0)
  generalize (0 : UInt64) = base
  induction bottom generalizing base with
  | nil => simp at hr
  | cons a xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · apply preserve
      change ((base ||| value r).toBitVec.getLsbD i) = true
      change (value r).toBitVec.getLsbD i = true at ht
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, ht, Bool.or_true]
    · exact ih hr _

theorem keepBottom (start extra : UInt64) (h : (extra >>> 21) = 0)
    (i : Fin 7) (hi : 3 ≤ i.val) : topWordRow start i = topWordRow (start ^^^ extra) i := by
  fin_cases i <;> try (exfalso; omega)
  all_goals simp [topWordRow, matrixRow, Nat.toUInt64, UInt64.toBitVec_ofNat'] at * <;> bv_decide

private theorem rowSumXor (start extra selector : UInt64) :
    matrixRowSum start selector ^^^ matrixRowSum (start ^^^ extra) selector = matrixRowSum extra selector := by
  apply UInt64.toBitVec_inj.mp
  simp [matrixRowSum, matrixRow]
  bv_decide

private theorem rowSum_truncated (w selector : UInt64) :
    ((matrixRowSum w selector).toBitVec.setWidth 7).toNat.toUInt64 = matrixRowSum w selector := by
  apply UInt64.toNat_inj.mp
  have hb := matrixRowSum_bound w selector
  change (matrixRowSum w selector).toNat < 128 at hb
  simp only [UInt64.toNat_toBitVec, BitVec.toNat_setWidth, Nat.toUInt64,
    UInt64.toNat_ofNat']
  omega

private theorem zero_mem_spanWords (basis : List (BitVec 7)) : 0 ∈ spanWords basis :=
  (mem_spanWords_iff _ _).mpr (by simpa [rowVector] using (Submodule.zero_mem (rowSpan basis)))

private theorem selectorRows (w : UInt64) :
    (((matrixRowSum w 1).toBitVec.setWidth 7 = topWordRow w 0) ∧
     ((matrixRowSum w 2).toBitVec.setWidth 7 = topWordRow w 1) ∧
     ((matrixRowSum w 4).toBitVec.setWidth 7 = topWordRow w 2) ∧
     ((matrixRowSum w 3).toBitVec.setWidth 7 = topWordRow w 0 ^^^ topWordRow w 1) ∧
     ((matrixRowSum w 5).toBitVec.setWidth 7 = topWordRow w 0 ^^^ topWordRow w 2) ∧
     ((matrixRowSum w 6).toBitVec.setWidth 7 = topWordRow w 1 ^^^ topWordRow w 2) ∧
     ((matrixRowSum w 7).toBitVec.setWidth 7 = topWordRow w 0 ^^^ topWordRow w 1 ^^^ topWordRow w 2)) := by
  simp [matrixRowSum, topWordRow, UInt64.toBitVec_ofNat', Nat.toUInt64]
  bv_decide

theorem completionMaskFor_has (choices : List UInt64) (start extra : UInt64) (i : Nat)
    (basis : List (BitVec 7)) (hw : choices[i]? = some extra) (hi : i < 64)
    (rc : completionConditions basis (start ^^^ extra)) :
    (completionMaskFor (completionTable choices) start basis).toBitVec.getLsbD i = true := by
  let s := spanWords basis
  let test := completionMatches (completionTable choices) s start
  let w := start ^^^ extra
  have keep (m : Nat) (hm : 1 ≤ m) (hm' : m < 8)
      (hx : (matrixRowSum w m.toUInt64).toBitVec.setWidth 7 ∈ s) :
      (test m).toBitVec.getLsbD i = true := by
    refine completionMatches_has _ _ _ _ _ _ hx ?_
    rw [rowSum_truncated, rowSumXor]
    exact completionTable_has choices extra i m hw hi hm hm'
  obtain ⟨r1,r2,r4,r3,r5,r6,r7⟩ := selectorRows w
  have k1 (h : topWordRow w 0 ∈ s) := keep 1 (by decide) (by decide) (r1.symm ▸ h)
  have k2 (h : topWordRow w 1 ∈ s) := keep 2 (by decide) (by decide) (r2.symm ▸ h)
  have k4 (h : topWordRow w 2 ∈ s) := keep 4 (by decide) (by decide) (r4.symm ▸ h)
  have k3 (h : topWordRow w 0 ^^^ topWordRow w 1 ∈ s) := keep 3 (by decide) (by decide) (r3.symm ▸ h)
  have k5 (h : topWordRow w 0 ^^^ topWordRow w 2 ∈ s) := keep 5 (by decide) (by decide) (r5.symm ▸ h)
  have k6 (h : topWordRow w 1 ^^^ topWordRow w 2 ∈ s) := keep 6 (by decide) (by decide) (r6.symm ▸ h)
  have k7 (h : topWordRow w 0 ^^^ topWordRow w 1 ^^^ topWordRow w 2 ∈ s) :=
    keep 7 (by decide) (by decide) (r7.symm ▸ h)
  have hzero : (0 : BitVec 7) ∈ s := zero_mem_spanWords _
  unfold completionConditions at rc
  dsimp only at rc
  unfold completionMaskFor
  change (match basis.length with
    | 0 => test 1 ||| test 2 ||| test 4 ||| test 3 ||| test 5 ||| test 6 ||| test 7
    | 1 => (test 1 ||| test 2 ||| test 3) &&& (test 1 ||| test 4 ||| test 5) &&& (test 2 ||| test 4 ||| test 6)
    | 2 => test 1 &&& test 2 &&& test 4
    | _ => 0).toBitVec.getLsbD i = true
  split at rc <;> rename_i hh
  all_goals try rw [hh]
  all_goals try contradiction
  all_goals simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    Bool.or_eq_true, Bool.and_eq_true]
  · rcases rc with h | h | h | h | h | h | h
    · simp [k1 (h.symm ▸ hzero)]
    · simp [k2 (h.symm ▸ hzero)]
    · simp [k4 (h.symm ▸ hzero)]
    · simp [k3 (h.symm ▸ hzero)]
    · simp [k5 (h.symm ▸ hzero)]
    · simp [k6 (h.symm ▸ hzero)]
    · simp [k7 (h.symm ▸ hzero)]
  · obtain ⟨ha,hb,hc⟩ := rc
    refine ⟨⟨?_,?_⟩,?_⟩
    · rcases ha with h | h | h
      · exact Or.inl (Or.inl (k1 h))
      · exact Or.inl (Or.inr (k2 h))
      · exact Or.inr (k3 h)
    · rcases hb with h | h | h
      · exact Or.inl (Or.inl (k1 h))
      · exact Or.inl (Or.inr (k4 h))
      · exact Or.inr (k5 h)
    · rcases hc with h | h | h
      · exact Or.inl (Or.inl (k2 h))
      · exact Or.inl (Or.inr (k4 h))
      · exact Or.inr (k6 h)
  · exact ⟨⟨k1 rc.1,k2 rc.2.1⟩,k4 rc.2.2⟩

end Lemmata.GF128Rank

end

/-! RowBatchFast -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

set_option maxHeartbeats 1500000

private def lowerWord (w : UInt64) : UInt64 :=
  (w >>> 21) &&& 0xfffffff

private def matrixRows (w : UInt64) : List (BitVec 7) :=
  List.ofFn (packedRows (m := 7) (n := 7) (ofMatrixWord w))

private theorem lowerWord_rows (w : UInt64) :
    matrixRows (lowerWord w) =
      [topWordRow w 3, topWordRow w 4, topWordRow w 5, topWordRow w 6, 0, 0, 0] := by
  have hh (i : Fin 7) :
      packedRows (m := 7) (n := 7) (ofMatrixWord (lowerWord w)) i =
        ![topWordRow w 3, topWordRow w 4, topWordRow w 5, topWordRow w 6, 0, 0, 0] i := by
    fin_cases i <;>
      simp [lowerWord, topWordRow, packedRows, matrixRow, ofMatrixWord, Nat.toUInt64] <;> bv_decide
  unfold matrixRows
  rw [funext hh]
  rfl

private theorem rowSpan_zeroList (xs : List (BitVec 7)) (h : ∀ x ∈ xs, x = 0) :
    rowSpan xs = ⊥ := by
  apply eq_bot_iff.mpr
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  simp [h x hx]

private theorem rowSpan_nil : rowSpan ([] : List (BitVec 7)) = ⊥ :=
  rowSpan_zeroList [] (by simp)

private theorem lowerWord_span (w : UInt64) :
    rowSpan (matrixRows (lowerWord w)) = rowSpan (bottomRowBasis w) := by
  let low := [topWordRow w 3, topWordRow w 4, topWordRow w 5, topWordRow w 6]
  change rowSpan (matrixRows (lowerWord w)) = rowSpan ((buildEchelon low).map Pivot.row)
  rw [(buildEchelon_spec low).2, lowerWord_rows]
  change rowSpan (low ++ [0,0,0]) = rowSpan low
  exact le_antisymm (span_le.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact subset_span ⟨x,hx,rfl⟩
    · have h : x = 0 := by simpa using hx
      simp [h]))
    (span_mono (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,List.mem_append_left _ hx,rfl⟩))

private theorem rowsRank (w : UInt64) :
    finrank F₂ (rowSpan (matrixRows w)) = (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank := by
  rw [matrixRows, packedRowSpan, Matrix.rank_eq_finrank_span_row]

private theorem zeroRows : rowSpan (matrixRows 0) = ⊥ := by
  apply rowSpan_zeroList
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change packedRows (m := 7) (n := 7) (0#49) i = 0
  simp [packedRows]

private theorem rowSelector_lt (w : UInt64) : (selectPivotRow w).toNat < 128 := by
  change (selectPivotRow w).toBitVec < 128
  unfold selectPivotRow matrixRow
  bv_decide

private theorem asRow (r : UInt64) (h : r.toNat < 128) :
    (r.toBitVec.setWidth 7).toNat.toUInt64 = r := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_toBitVec, BitVec.toNat_setWidth, Nat.toUInt64, UInt64.toNat_ofNat']
  omega

private theorem selector_zero_iff (w : UInt64) (ht : w.toNat < 2 ^ 49) :
    selectPivotRow w = 0 ↔ w = 0 := by
  constructor
  · intro h
    by_contra hn
    exact pivotRowOfWord_nonzero w ht hn (by rw [h]; rfl)
  · rintro rfl
    simp [selectPivotRow, matrixRow]

private theorem clearPivot_zero : clearPivotWord 0 = 0 := by
  simp [clearPivotWord, clearSelectedRow]

private def selectedBasis (bottom : UInt64) : List (BitVec 7) :=
  if bottom = 0 then []
  else
    let r := (selectPivotRow bottom).toBitVec.setWidth 7
    let next := clearPivotWord bottom
    if next = 0 then [r] else [r, (selectPivotRow next).toBitVec.setWidth 7]

private theorem selectedBasis_data (bottom : UInt64) (ht : bottom.toNat < 2 ^ 49)
    (hr : finrank F₂ (rowSpan (matrixRows bottom)) ≤ 2) :
    clearPivotWord (clearPivotWord bottom) = 0 ∧
    rowSpan (selectedBasis bottom) = rowSpan (matrixRows bottom) ∧
    finrank F₂ (rowSpan (selectedBasis bottom)) = (selectedBasis bottom).length := by
  by_cases hz : bottom = 0
  · subst bottom
    have hb : selectedBasis 0 = [] := by
      unfold selectedBasis
      rw [if_pos (rfl : (0 : UInt64) = 0)]
    rw [hb,rowSpan_nil,zeroRows,finrank_bot,List.length_nil,clearPivot_zero,clearPivot_zero]
    exact ⟨rfl,rfl,rfl⟩
  · have hn := clearPivotWord_lt bottom ht
    have hs := matrixRankStep_word bottom ht hz
    have hspan := clearPivotWord_rowSpan bottom ht hz
    change rowSpan (matrixRows bottom) =
      rowSpan ((selectPivotRow bottom).toBitVec.setWidth 7 :: matrixRows (clearPivotWord bottom)) at hspan
    rw [rowSpan_cons] at hspan
    by_cases hz' : clearPivotWord bottom = 0
    · have hr' := (rankOfWord_zero_iff _ hn).mpr hz'
      rw [rowsRank] at hr
      have hh : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord bottom)).rank = 1 := by omega
      refine ⟨by rw [hz', clearPivot_zero], ?_, ?_⟩
      · rw [selectedBasis, if_neg hz, if_pos hz', rowSpan_cons, hspan, hz', zeroRows]
        simp [rowSpan_nil]
      · have hb : selectedBasis bottom = [(selectPivotRow bottom).toBitVec.setWidth 7] := by
          simp [selectedBasis, hz, hz']
        rw [show (selectedBasis bottom).length = 1 by rw [hb]; rfl]
        have he : rowSpan (selectedBasis bottom) = rowSpan (matrixRows bottom) := by
          rw [hb, rowSpan_cons, hspan, hz', zeroRows]
          simp [rowSpan_nil]
        rw [he, rowsRank, hh]
    · have hs' := matrixRankStep_word _ hn hz'
      have ht' := clearPivotWord_lt _ hn
      have hr' : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (clearPivotWord (clearPivotWord bottom)))).rank = 0 := by
        rw [rowsRank] at hr
        omega
      have hzero := (rankOfWord_zero_iff _ ht').mp hr'
      have hspan' := clearPivotWord_rowSpan _ hn hz'
      change rowSpan (matrixRows (clearPivotWord bottom)) =
        rowSpan ((selectPivotRow (clearPivotWord bottom)).toBitVec.setWidth 7 ::
          matrixRows (clearPivotWord (clearPivotWord bottom))) at hspan'
      rw [rowSpan_cons, hzero, zeroRows] at hspan'
      have he : rowSpan (selectedBasis bottom) = rowSpan (matrixRows bottom) := by
        simp only [selectedBasis, hz, hz', ite_false, rowSpan_cons, hspan, hspan']
        simp [rowSpan_nil]
      refine ⟨hzero, he, ?_⟩
      rw [he, rowsRank]
      simp only [selectedBasis, hz, hz', ite_false, List.length_cons, List.length_nil]
      omega

private theorem asRow_xor (a b : UInt64) (ha : a.toNat < 128) (hb : b.toNat < 128) :
    (a.toBitVec.setWidth 7 ^^^ b.toBitVec.setWidth 7).toNat.toUInt64 = a ^^^ b := by
  rw [← BitVec.setWidth_xor, ← UInt64.toBitVec_xor, asRow]
  rw [UInt64.toNat_xor]
  exact Nat.xor_lt_two_pow (n := 7) ha hb

private theorem fastMatches_eq (table : CompletionTable) (start : UInt64) (m : Nat) (p q : UInt64)
    (hp : p.toNat < 128) (hq : q.toNat < 128) :
    fastCompletionMatches table (matrixRowSum start m.toUInt64) m p q =
      completionMatches table (spanWords (if p = 0 then []
        else if q = 0 then [p.toBitVec.setWidth 7] else [p.toBitVec.setWidth 7,q.toBitVec.setWidth 7]))
        start m := by
  by_cases hp' : p = 0
  · simp [fastCompletionMatches, hp', spanWords, completionMatches]
  · have hpw := asRow p hp
    have hqw := asRow q hq
    have hxor := asRow_xor p q hp hq
    by_cases hq' : q = 0
    · simp [fastCompletionMatches, hp', hq', spanWords, completionMatches, hpw,
        Nat.mod_eq_of_lt hp]
    · simp [fastCompletionMatches, hp', hq', spanWords, completionMatches, hpw, hqw, hxor,
        Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq, UInt64.xor_assoc,
        Nat.mod_eq_of_lt (by have := Nat.xor_lt_two_pow (n := 7) hp hq; omega :
          (p.toNat ^^^ q.toNat) < 18446744073709551616)]
      ac_rfl

private theorem matrixRowSum_top (w : UInt64) :
    matrixRowSum w 1 = matrixRow w 0 ∧ matrixRowSum w 2 = matrixRow w 1 ∧
    matrixRowSum w 4 = matrixRow w 2 ∧ matrixRowSum w 3 = matrixRow w 0 ^^^ matrixRow w 1 ∧
    matrixRowSum w 5 = matrixRow w 0 ^^^ matrixRow w 2 ∧
    matrixRowSum w 6 = matrixRow w 1 ^^^ matrixRow w 2 ∧
    matrixRowSum w 7 = matrixRow w 0 ^^^ matrixRow w 1 ^^^ matrixRow w 2 := by
  unfold matrixRowSum
  bv_decide

set_option maxHeartbeats 3000000 in
private theorem fastCompletionMask_eq (table : CompletionTable) (start : UInt64)
    (ht : (lowerWord start).toNat < 2 ^ 49)
    (hc : clearPivotWord (clearPivotWord (lowerWord start)) = 0) :
    fastCompletionMask table start = completionMaskFor table start (selectedBasis (lowerWord start)) := by
  let bottom := lowerWord start
  let p := selectPivotRow bottom
  let next := clearPivotWord bottom
  let q := selectPivotRow next
  let basis := selectedBasis bottom
  have hp0 : p = 0 ↔ bottom = 0 := selector_zero_iff bottom ht
  have hq0 : q = 0 ↔ next = 0 := selector_zero_iff next (clearPivotWord_lt _ ht)
  have he : basis = if p = 0 then [] else if q = 0 then [p.toBitVec.setWidth 7]
      else [p.toBitVec.setWidth 7,q.toBitVec.setWidth 7] := by
    simp only [basis, selectedBasis, hp0, hq0, p, q, next]
  have hp := rowSelector_lt bottom
  have hq := rowSelector_lt next
  obtain ⟨h1,h2,h4,h3,h5,h6,h7⟩ := matrixRowSum_top start
  let test := fun i r => fastCompletionMatches table r i p q
  let expected := completionMatches table (spanWords basis) start
  have htest (i : Nat) : test i (matrixRowSum start i.toUInt64) = expected i := by
    change fastCompletionMatches table (matrixRowSum start i.toUInt64) i p q = _
    rw [fastMatches_eq table start i p q hp hq, ← he]
  have e1 : test 1 (matrixRow start 0) = expected 1 := h1 ▸ htest 1
  have e2 : test 2 (matrixRow start 1) = expected 2 := h2 ▸ htest 2
  have e4 : test 4 (matrixRow start 2) = expected 4 := h4 ▸ htest 4
  have e3 : test 3 (matrixRow start 0 ^^^ matrixRow start 1) = expected 3 := h3 ▸ htest 3
  have e5 : test 5 (matrixRow start 0 ^^^ matrixRow start 2) = expected 5 := h5 ▸ htest 5
  have e6 : test 6 (matrixRow start 1 ^^^ matrixRow start 2) = expected 6 := h6 ▸ htest 6
  have e7 : test 7 (matrixRow start 0 ^^^ matrixRow start 1 ^^^ matrixRow start 2) = expected 7 := h7 ▸ htest 7
  let a := matrixRow start 0
  let b := matrixRow start 1
  let c := matrixRow start 2
  change (if clearPivotWord next != 0 then 0
    else if q != 0 then test 1 a &&& test 2 b &&& test 4 c else
      if p != 0 then
        (test 1 a ||| test 2 b ||| test 3 (a ^^^ b)) &&&
        (test 1 a ||| test 4 c ||| test 5 (a ^^^ c)) &&&
        (test 2 b ||| test 4 c ||| test 6 (b ^^^ c))
      else test 1 a ||| test 2 b ||| test 4 c ||| test 3 (a ^^^ b) ||| test 5 (a ^^^ c) |||
        test 6 (b ^^^ c) ||| test 7 (a ^^^ b ^^^ c)) = completionMaskFor table start basis
  simp only [show clearPivotWord next = 0 from hc, bne_self_eq_false, Bool.false_eq_true, ite_false,
    a,b,c,e1,e2,e3,e4,e5,e6,e7]
  change _ = (match basis.length with
    | 0 => expected 1 ||| expected 2 ||| expected 4 ||| expected 3 ||| expected 5 ||| expected 6 ||| expected 7
    | 1 => (expected 1 ||| expected 2 ||| expected 3) &&&
        (expected 1 ||| expected 4 ||| expected 5) &&& (expected 2 ||| expected 4 ||| expected 6)
    | 2 => expected 1 &&& expected 2 &&& expected 4
    | _ => 0)
  by_cases hp' : p = 0
  · have hb := hp0.mp hp'
    have hq' : q = 0 := hq0.mpr (by rw [show next = clearPivotWord bottom from rfl, hb, clearPivot_zero])
    simp [he, hp', hq']
  · by_cases hq' : q = 0
    · simp [he, hp', hq']
    · simp [he, hp', hq']

theorem fastCompletionMask_has (choices : List UInt64) (start extra : UInt64) (i : Nat)
    (hw : choices[i]? = some extra) (hi : i < 64) (hbottom : (extra >>> 21) = 0)
    (hr : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord (start ^^^ extra))).rank ≤ 2) :
    (fastCompletionMask (completionTable choices) start).toBitVec.getLsbD i = true := by
  let bottom := lowerWord start
  have ht : bottom.toNat < 2 ^ 49 := by
    unfold bottom lowerWord
    rw [UInt64.toNat_and]
    exact Nat.and_le_right.trans_lt (by decide)
  obtain ⟨_,hs⟩ := bottomRowBasis_data start (start ^^^ extra) (keepBottom start extra hbottom)
  have hwhole : finrank F₂ (rowSpan (List.ofFn (topWordRow (start ^^^ extra)))) ≤ 2 := by
    have hh : List.ofFn (topWordRow (start ^^^ extra)) = matrixRows (start ^^^ extra) :=
      congrArg List.ofFn (funext (topWordRow_eq _))
    rw [hh, rowsRank]
    exact hr
  have hle : rowSpan (matrixRows bottom) ≤ rowSpan (List.ofFn (topWordRow (start ^^^ extra))) := by
    rw [lowerWord_span]
    exact hs
  obtain ⟨hc,he,hd⟩ := selectedBasis_data bottom ht ((finrank_mono hle).trans hwhole)
  rw [fastCompletionMask_eq _ _ ht hc]
  exact completionMaskFor_has choices start extra i _ hw hi
    (completionRankConditions_of_span _ _ hd (he.symm ▸ hle) hr)

end Lemmata.GF128Rank

end
