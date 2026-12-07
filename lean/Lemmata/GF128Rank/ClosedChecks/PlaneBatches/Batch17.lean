module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch17

def tasks : List PlaneTask := [(.five, 10), (.three, 63), (.three, 91), (.thirteen, 10), (.thirteen, 12), (.thirteen, 19), (.thirteen, 16), (.thirteen, 7)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch17
