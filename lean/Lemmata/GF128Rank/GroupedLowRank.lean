module

public import Lemmata.GF128Rank.GroupedLowRankCompute
public import Lemmata.GF128Rank.GroupedZero
public import Lemmata.GF128Rank.SmallRank
public import Lemmata.GF128Rank.LowRankCover

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

theorem mem_filterSplitCensus (seed census : List (BitVec 49)) (w : BitVec 49) :
    w ∈ filterSplitCensus seed census ↔ w ∈ census ∧
      packedOperator w ∉ packedSpan seed ∧ packedOperator w ∈ packedSpan (addPackedSlices seed) := by
  have h (rows : List (BitVec 49)) :
      reduceEchelon (buildEchelon rows) w = 0 ↔ packedOperator w ∈ packedSpan rows := by
    rw [reduceEchelon_eq_zero_iff _ (buildEchelon_spec rows).1, (buildEchelon_spec rows).2,
      ← mem_spanWords_iff, packedOperator_mem_packedSpan_iff]
  simp only [filterSplitCensus, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, h]

end Lemmata.GF128Rank
