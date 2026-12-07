module

public import Lemmata.GF128Rank.FinalLiftNative.Full
public import Lemmata.GF128Rank.CutChecks.Parity.Coverage
public import Lemmata.GF128Rank.CutChecks.Residual.Coverage

@[expose] public section

namespace Lemmata.GF128Rank.CutChecks

private theorem representatives9_length : ∀ l ∈ Parity.representatives, l.length = 5 := by
  have h : Parity.representatives.all (fun l => l.length == 5) = true := by decide +kernel
  exact fun l hl => beq_iff_eq.mp (List.all_eq_true.mp h l hl)

theorem coverage : TwoTypeCutCoverage :=
  twoTypeCutCoverage_of_catalogues Parity.representatives representatives13 representatives9_length
    Parity.systematic_parity_covered Residual.residual13_coverage Lemmata.GF128Rank.FinalLiftNative.coverage

end Lemmata.GF128Rank.CutChecks
