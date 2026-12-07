module

public import Lemmata.GF128Rank.SmallRankCompute
public import Lemmata.GF128Rank.SpanEnumeration
public import Lemmata.GF128Rank.RankTwoFactors

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

theorem rowSpan_cons {n : Nat} (a : BitVec n) (xs : List (BitVec n)) :
    rowSpan (a :: xs) = F₂ ∙ rowVector a ⊔ rowSpan xs := by
  unfold rowSpan
  rw [← span_insert]
  congr 1
  ext x
  simp [eq_comm]

private theorem rowSpan_cons_swap {n : Nat} (xs ys : List (BitVec n)) (a : BitVec n) :
    rowSpan (xs ++ a :: ys) = rowSpan (a :: (xs ++ ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, rowSpan_cons, ih, sup_left_comm]

theorem checkSmallRowRank_spec {n : Nat} (basis rows : List (BitVec n)) (budget : Nat)
    (h : finrank F₂ (rowSpan basis) = basis.length) :
    checkSmallRowRank (spanWords basis) budget rows = true ↔
      finrank F₂ (rowSpan (basis ++ rows)) ≤ basis.length + budget := by
  induction rows generalizing basis budget with
  | nil =>
    rw [List.append_nil, h]
    simp [checkSmallRowRank.eq_def]
  | cons a rows ih =>
    have he := rowSpan_cons_swap basis rows a
    have hbase : rowSpan basis ≤ rowSpan (basis ++ rows) := by
      apply span_mono
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, List.mem_append_left _ hx, rfl⟩
    rw [checkSmallRowRank.eq_def, he]
    dsimp only
    split
    · rename_i hmem
      have ha := (mem_spanWords_iff _ _).mp (List.contains_iff_mem.mp hmem)
      rw [rowSpan_cons, sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr (hbase ha))]
      exact ih basis budget h
    · rename_i hn
      have ha : rowVector a ∉ rowSpan basis := by
        intro hm
        exact hn (List.contains_iff_mem.mpr ((mem_spanWords_iff _ _).mpr hm))
      have hnext : finrank F₂ (rowSpan (a :: basis)) = (a :: basis).length := by
        rw [rowSpan_cons, sup_comm, finrank_sup_span_singleton ha, List.length_cons, h]
      cases budget with
      | zero =>
        have hle : rowSpan (a :: basis) ≤ rowSpan (a :: (basis ++ rows)) := by
          rw [rowSpan_cons, rowSpan_cons]
          exact sup_le_sup_left hbase _
        have hh := finrank_mono hle
        rw [hnext, List.length_cons] at hh
        simp only [Nat.add_zero, Bool.false_eq_true, false_iff]
        omega
      | succ k =>
        have hh := ih (a :: basis) k hnext
        simpa [spanWords, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem packedRowSpan (w : BitVec 49) :
    rowSpan (List.ofFn (packedRows (m := 7) (n := 7) w)) =
      span F₂ (Set.range (matrixOfPacked (m := 7) (n := 7) w).row) := by
  have hw (i : Fin 7) : rowVector (packedRows w i) = (matrixOfPacked (m := 7) (n := 7) w).row i := by
    exact congrArg (fun M => M.row i) (packedRows_eq_matrix (m := 7) (n := 7) w)
  unfold rowSpan
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(hw i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,hw i⟩

theorem packedRankRows_eq (w : BitVec 49) : packedRankRows w = packedExactRank w := by
  rw [packedExactRank_spec, Matrix.rank_eq_finrank_span_row, ← packedRowSpan]
  unfold packedRankRows
  rw [← (buildEchelon_spec _).2]
  exact (finrank_echelon_span _ (buildEchelon_spec _).1).symm

theorem packedSmallRank_iff (budget : Nat) (w : BitVec 49) :
    packedSmallRank budget w = true ↔ finrank F₂ (LinearMap.range (packedOperator w)) ≤ budget := by
  rw [packedSmallRank, finrank_packedOperator, Matrix.rank_eq_finrank_span_row]
  rw [← packedRowSpan]
  have hnil : rowSpan ([] : List (BitVec 7)) = ⊥ := by simp [rowSpan]
  have h := checkSmallRowRank_spec [] (List.ofFn (packedRows (m := 7) (n := 7) w)) budget
    (by simp [hnil])
  simpa only [spanWords, List.nil_append, List.length_nil, Nat.zero_add] using h

end Lemmata.GF128Rank
