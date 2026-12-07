module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch11

def tasks : List PlaneTask := [(.five, 32), (.three, 17), (.three, 30), (.three, 43), (.three, 58), (.three, 81), (.five, 59), (.five, 53), (.thirteen, 46), (.thirteen, 48), (.thirteen, 42)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch11
