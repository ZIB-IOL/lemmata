module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch15

def tasks : List PlaneTask := [(.five, 44), (.three, 60), (.three, 86), (.five, 34), (.thirteen, 63), (.thirteen, 37), (.thirteen, 6), (.thirteen, 92), (.thirteen, 40)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch15
