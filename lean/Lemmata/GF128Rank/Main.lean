module

public import Lemmata.GF128Rank.CutChecks.Coverage
public import Lemmata.GF128Rank.ClosedChecks.Planes

public section

namespace Lemmata.GF128Rank

-- DOCS_BEGIN_MAIN
/-- Multiplication modulo `t^7 + t + 1` has rank 21 in the power basis.
The bilinear formulas may use arbitrary linear forms on each input. -/
theorem multiplication_rank : tensorRank = 21 ∧ ∀ r, BilinearRankLE r ↔ 21 ≤ r := by
  have lower3 := excludesExtensions_typeThree_checked ClosedChecks.excludesZero
    ClosedChecks.checkedRank14.1
  have lower5 := excludesExtensions_typeFive_checked ClosedChecks.excludes13
    ClosedChecks.excludesZero ClosedChecks.checkedRank14.2
  have h := tensorRank_eq21_of_restriction_exclusions CutChecks.coverage
    ClosedChecks.excludes13 lower3 lower5
  exact ⟨h, fun r => by rw [← tensorRankLE_iff_bilinearRankLE, ← tensorRank_le_iff, h]⟩
-- DOCS_END_MAIN

end Lemmata.GF128Rank
