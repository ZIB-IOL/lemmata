module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch07

def tasks : List PlaneTask := [(.five, 18), (.three, 13), (.three, 26), (.three, 39), (.three, 53), (.three, 73), (.five, 19), (.five, 57), (.thirteen, 35)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch07
