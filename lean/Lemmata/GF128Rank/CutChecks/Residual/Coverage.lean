module

public import Lemmata.GF128Rank.ResidualCatalogue
public import Lemmata.GF128Rank.CutChecks.Parity.Representatives
public import Lemmata.GF128Rank.CutChecks.Residual.Certificates

@[expose] public section

namespace Lemmata.GF128Rank.CutChecks.Residual

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem residual13_coverage : Residual13Coverage Parity.representatives representatives13 := by
  intro l hl a b c h
  have he : Certificates.records.map ResidualShardRecord.tail = Parity.representatives := rfl
  rw [← he] at hl
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hl
  exact checkResidualCatalogue_covers _ _ _ (List.all_eq_true.mp Certificates.checked row hr) a b c h

end Lemmata.GF128Rank.CutChecks.Residual
