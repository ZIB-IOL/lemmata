module

public import Lemmata.GF128Rank.RowBatchCompute
public import Lemmata.GF128Rank.SmallMatrix
public import Lemmata.GF128Rank.SmallRank
public meta import Std.Tactic.BVDecide

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

def topWordRow (w : UInt64) (i : Fin 7) : BitVec 7 :=
  (matrixRow w i.val.toUInt64).toBitVec.setWidth 7

theorem topWordRow_eq (w : UInt64) (i : Fin 7) :
    topWordRow w i = packedRows (m := 7) (n := 7) (ofMatrixWord w) i :=
  rowOfUInt w i

private theorem rowSpan_prefix {n : Nat} (xs ys : List (BitVec n)) :
    rowSpan (xs ++ ys) = rowSpan xs ⊔ rowSpan ys := by
  induction xs with
  | nil => simp [rowSpan]
  | cons x xs ih => simp only [List.cons_append, rowSpan_cons, ih, sup_assoc]

private theorem rowSpan_mono {n : Nat} {xs ys : List (BitVec n)} (h : xs ⊆ ys) :
    rowSpan xs ≤ rowSpan ys := by
  apply span_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,h hx,rfl⟩

private theorem addCheck_of_rank (xs basis : List (BitVec 7)) (w : UInt64)
    (hb : finrank F₂ (rowSpan basis) = basis.length)
    (hbase : rowSpan basis ≤ rowSpan (List.ofFn (topWordRow w)))
    (hx : xs ⊆ List.ofFn (topWordRow w))
    (hr : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank ≤ 2) :
    checkSmallRowRank (spanWords basis) (2 - basis.length) xs = true := by
  have hh : finrank F₂ (rowSpan (List.ofFn (topWordRow w))) ≤ 2 := by
    rw [show List.ofFn (topWordRow w) = List.ofFn (packedRows (m := 7) (n := 7) (ofMatrixWord w)) from congrArg List.ofFn (funext (topWordRow_eq w)),
      packedRowSpan, ← Matrix.rank_eq_finrank_span_row]
    exact hr
  apply (checkSmallRowRank_spec _ _ _ hb).mpr
  rw [rowSpan_prefix]
  exact (finrank_mono (sup_le hbase (rowSpan_mono hx))).trans (hh.trans (by omega))

theorem bottomRowBasis_data (start w : UInt64)
    (h : ∀ i : Fin 7, 3 ≤ i.val → topWordRow start i = topWordRow w i) :
    finrank F₂ (rowSpan (bottomRowBasis start)) = (bottomRowBasis start).length ∧
      rowSpan (bottomRowBasis start) ≤ rowSpan (List.ofFn (topWordRow w)) := by
  let rows := [topWordRow start 3, topWordRow start 4, topWordRow start 5, topWordRow start 6]
  change finrank F₂ (rowSpan ((buildEchelon rows).map Pivot.row)) =
      ((buildEchelon rows).map Pivot.row).length ∧
    rowSpan ((buildEchelon rows).map Pivot.row) ≤ _
  have hs := buildEchelon_spec rows
  constructor
  · simpa only [List.length_map] using finrank_echelon_span _ hs.1
  · rw [hs.2]
    apply rowSpan_mono
    intro x hx
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [h _ (by decide)]; exact List.mem_ofFn.mpr ⟨_,rfl⟩

private theorem tripleCheck (a b c : BitVec 7)
    (h : checkSmallRowRank [0] 2 [a,b,c] = true) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ a ^^^ b = 0 ∨ a ^^^ c = 0 ∨ b ^^^ c = 0 ∨
      a ^^^ b ^^^ c = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : b = 0
  · exact Or.inr (Or.inl hb)
  by_cases hab : b = a
  · simp [hab]
  simp [checkSmallRowRank, ha, hb, hab] at h
  rcases h with h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · right; right; right; right; right; right
    rw [h]
    bv_decide

private theorem pairCheck (s : List (BitVec 7)) (a b : BitVec 7)
    (h : checkSmallRowRank s 1 [a,b] = true) : a ∈ s ∨ b ∈ s ∨ a ^^^ b ∈ s := by
  by_cases ha : s.contains a = true
  · exact Or.inl (List.contains_iff_mem.mp ha)
  · rw [checkSmallRowRank, if_neg ha, checkSmallRowRank] at h
    split at h
    · rename_i hcontains
      obtain h | h := List.mem_append.mp (List.contains_iff_mem.mp hcontains)
      · exact Or.inr (Or.inl h)
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
        right; right
        rw [← he, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        exact hr
    · contradiction

private theorem singleCheck (s : List (BitVec 7)) (a : BitVec 7)
    (h : checkSmallRowRank s 0 [a] = true) : a ∈ s := by
  rw [checkSmallRowRank] at h
  split at h
  · exact List.contains_iff_mem.mp (by assumption)
  · contradiction

def completionConditions (basis : List (BitVec 7)) (w : UInt64) : Prop :=
    let s := spanWords basis
    let a := topWordRow w 0
    let b := topWordRow w 1
    let c := topWordRow w 2
    match basis.length with
    | 0 => a = 0 ∨ b = 0 ∨ c = 0 ∨ a ^^^ b = 0 ∨ a ^^^ c = 0 ∨ b ^^^ c = 0 ∨ a ^^^ b ^^^ c = 0
    | 1 => (a ∈ s ∨ b ∈ s ∨ a ^^^ b ∈ s) ∧ (a ∈ s ∨ c ∈ s ∨ a ^^^ c ∈ s) ∧
        (b ∈ s ∨ c ∈ s ∨ b ^^^ c ∈ s)
    | 2 => a ∈ s ∧ b ∈ s ∧ c ∈ s
    | _ => False

theorem completionRankConditions_of_span (basis : List (BitVec 7)) (w : UInt64)
    (hd : finrank F₂ (rowSpan basis) = basis.length)
    (hs : rowSpan basis ≤ rowSpan (List.ofFn (topWordRow w)))
    (hr : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank ≤ 2) :
    completionConditions basis w := by
  have rankBound : finrank F₂ (rowSpan (List.ofFn (topWordRow w))) ≤ 2 := by
    rw [show List.ofFn (topWordRow w) = List.ofFn (packedRows (m := 7) (n := 7) (ofMatrixWord w)) from congrArg List.ofFn (funext (topWordRow_eq w)),
      packedRowSpan, ← Matrix.rank_eq_finrank_span_row]
    exact hr
  have hb : basis.length ≤ 2 := hd ▸ (finrank_mono hs).trans rankBound
  have hcheck (xs : List (BitVec 7)) (hx : xs ⊆ List.ofFn (topWordRow w)) :=
    addCheck_of_rank xs basis w hd hs hx hr
  have hm (i : Fin 7) : topWordRow w i ∈ List.ofFn (topWordRow w) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  unfold completionConditions
  dsimp only
  interval_cases hl : basis.length
  · simp only [hl]
    have hn := List.length_eq_zero_iff.mp hl
    apply tripleCheck
    simpa only [hn, List.length_nil, Nat.sub_zero, spanWords] using
      hcheck [topWordRow w 0, topWordRow w 1, topWordRow w 2] (by simp [hm])
  · simp only [hl]
    refine ⟨pairCheck _ _ _ ?_,pairCheck _ _ _ ?_,pairCheck _ _ _ ?_⟩
    all_goals simpa only [hl] using hcheck _ (by simp [hm])
  · simp only [hl]
    refine ⟨singleCheck _ _ ?_,singleCheck _ _ ?_,singleCheck _ _ ?_⟩
    all_goals simpa only [hl] using hcheck _ (by simp [hm])

theorem completionRankConditions (start w : UInt64)
    (h : ∀ i : Fin 7, 3 ≤ i.val → topWordRow start i = topWordRow w i)
    (hr : (matrixOfPacked (m := 7) (n := 7) (ofMatrixWord w)).rank ≤ 2) :
    completionConditions (bottomRowBasis start) w := by
  obtain ⟨hd,hs⟩ := bottomRowBasis_data start w h
  exact completionRankConditions_of_span _ _ hd hs hr

end Lemmata.GF128Rank
