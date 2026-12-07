module

public import Lemmata.GF128Rank.NativeCuts
public import Lemmata.GF128Rank.CutChecks.Representatives
public meta import Lemmata.GF128Rank.NativeCuts
public meta import Lemmata.GF128Rank.CutChecks.Representatives

@[expose] public section

namespace Lemmata.GF128Rank.FinalLiftNative.Batch4

def tasks : List FinalLiftTask :=
  ((CutChecks.representatives13.drop 27).take 5).map fun residual =>
    ⟨residual, shortResidualCuts residual⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked : tasks.all FinalLiftTask.check = true := by native_decide

end Lemmata.GF128Rank.FinalLiftNative.Batch4
