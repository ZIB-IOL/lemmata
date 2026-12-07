module

public import Lemmata.GF128Rank.PackedQuotient

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

private theorem rowSpan_cons_word {n : ℕ} (a : BitVec n) (xs : List (BitVec n)) :
    rowSpan (a :: xs) = F₂ ∙ rowVector a ⊔ rowSpan xs := by
  unfold rowSpan
  have he : rowVector '' {row : BitVec n | row ∈ a :: xs} =
      insert (rowVector a) (rowVector '' {row : BitVec n | row ∈ xs}) := by
    ext x
    simp [eq_comm]
  rw [he, span_insert]

theorem mem_spanWords_iff {n : ℕ} (xs : List (BitVec n)) (x : BitVec n) :
    x ∈ spanWords xs ↔ rowVector x ∈ rowSpan xs := by
  induction xs generalizing x with
  | nil =>
    have hz : rowVector (0 : BitVec n) = 0 := rowVector_zero
    simp only [spanWords, List.mem_singleton, rowSpan, List.not_mem_nil, Set.ofPred_false,
      Set.image_empty, span_empty, Submodule.mem_bot]
    rw [← hz, rowVector_injective.eq_iff]
  | cons a xs ih =>
    rw [spanWords, List.mem_append, List.mem_map, rowSpan_cons_word, mem_sup]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨0, zero_mem _, rowVector x, (ih x).mp hx, zero_add _⟩
      · exact ⟨rowVector a, subset_span (by simp), rowVector y, (ih y).mp hy,
          (rowVector_xor a y).symm⟩
    · rintro ⟨u, hu, z, hz, he⟩
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hu
      rcases eq_zero_or_one c with rfl | rfl
      · left
        apply (ih x).mpr
        rw [zero_smul, zero_add] at he
        exact he ▸ hz
      · right
        let y := packCoordinates z
        refine ⟨y, (ih y).mpr (by simpa [y] using hz), rowVector_injective ?_⟩
        rw [rowVector_xor, show rowVector y = z by simp [y]]
        simpa using he

theorem packedOperator_mem_packedSpan_iff (xs : List (BitVec 49)) (w : BitVec 49) :
    packedOperator w ∈ packedSpan xs ↔ w ∈ spanWords xs := by
  rw [mem_spanWords_iff]
  constructor
  · rintro ⟨x, hx, hw⟩
    change flatOperator x = flatOperator (rowVector w) at hw
    rwa [flatOperator.injective hw] at hx
  · exact fun h => ⟨rowVector w, h, rfl⟩

theorem finrank_packedOperator (w : BitVec 49) :
    finrank F₂ (LinearMap.range (packedOperator w)) = (matrixOfPacked (m := 7) (n := 7) w).rank := by
  rw [Matrix.rank_eq_finrank_range_toLin _ powerBasis powerBasis, ← packedOperator_matrix]
  rw [Matrix.toLin_toMatrix]

/-- Exact specification of the external rank-at-most-two witnesses: low-rank
members of the larger span that have a nonzero tag modulo the smaller span. -/
def externalLowRank (small large : List (BitVec 49)) : List (BitVec 49) :=
  let ps := buildEchelon small
  (spanWords ((buildEchelon large).map Pivot.row)).filter fun w =>
    packedRankLETwo (List.ofFn (packedRows (m := 7) (n := 7) w)) && (reduceEchelon ps w != 0)

theorem mem_externalLowRank (small large : List (BitVec 49)) (w : BitVec 49) :
    w ∈ externalLowRank small large ↔
      packedOperator w ∈ packedSpan large ∧ packedOperator w ∉ packedSpan small ∧
        finrank F₂ (LinearMap.range (packedOperator w)) ≤ 2 := by
  have hz : reduceEchelon (buildEchelon small) w = 0 ↔ packedOperator w ∈ packedSpan small := by
    rw [reduceEchelon_eq_zero_iff _ (buildEchelon_spec small).1, (buildEchelon_spec small).2,
      ← mem_spanWords_iff, packedOperator_mem_packedSpan_iff]
  have hl : w ∈ spanWords ((buildEchelon large).map Pivot.row) ↔
      packedOperator w ∈ packedSpan large := by
    rw [mem_spanWords_iff, (buildEchelon_spec large).2, ← mem_spanWords_iff,
      packedOperator_mem_packedSpan_iff]
  simp only [externalLowRank, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    packedRankLETwo_iff_packedMatrix, finrank_packedOperator]
  exact and_congr hl (and_comm.trans (and_congr (not_congr hz) Iff.rfl))

end Lemmata.GF128Rank
