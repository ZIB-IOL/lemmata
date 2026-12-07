module

public import Lemmata.GF128Rank.TwoCutTransfer
public import Lemmata.GF128Rank.CutChecks.Parity.Representatives
public import Lemmata.GF128Rank.CutChecks.Representatives
public import Lemmata.GF128Rank.NativeCuts
public meta import Lemmata.GF128Rank.CutChecks.Parity.Representatives
public meta import Lemmata.GF128Rank.CutChecks.Representatives
public meta import Lemmata.GF128Rank.NativeCuts

@[expose] public section

namespace Lemmata.GF128Rank.CutChecks.Residual

set_option maxHeartbeats 0 in
theorem checked : checkResidualCoverage Parity.representatives representatives13 = true := by
  native_decide

theorem residual13_coverage : Residual13Coverage Parity.representatives representatives13 := by
  intro l hl a b c h
  have ht := List.all_eq_true.mp checked l hl
  have ha := List.all_eq_true.mp ht a (mem_maskWords a)
  have hc := List.all_eq_true.mp ha (b,c) h
  obtain ⟨⟨rep, profile⟩, hrep, he⟩ := List.any_eq_true.mp hc
  obtain ⟨r, hr, hpair⟩ := List.mem_map.mp hrep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  let input := normalizeResidual13 (residualTail l) a b c
  change checkResidualEquivalence input r (residualProfile input) (residualProfile r)
    (residualBasis (residualProfile input)) = true at he
  refine ⟨r, hr, ?_⟩
  unfold checkResidualEquivalence at he
  split at he
  · contradiction
  · split at he
    · contradiction
    · exact checkColumnEquivalence_sound _ _ _ _ he

end Lemmata.GF128Rank.CutChecks.Residual
