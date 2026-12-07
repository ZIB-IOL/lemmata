module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch18

def tasks : List PlaneTask := [(.five, 92), (.three, 70), (.five, 33), (.five, 72), (.thirteen, 54), (.thirteen, 4), (.thirteen, 22), (.five, 87)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch18
