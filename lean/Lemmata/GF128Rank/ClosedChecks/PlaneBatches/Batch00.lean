module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch00

def tasks : List PlaneTask := [(.three, 0), (.three, 6), (.three, 19), (.three, 32), (.three, 46), (.three, 64), (.three, 92), (.thirteen, 73), (.thirteen, 27), (.thirteen, 55), (.thirteen, 15), (.thirteen, 80)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch00
