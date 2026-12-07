module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch06

def tasks : List PlaneTask := [(.five, 9), (.three, 12), (.three, 25), (.three, 38), (.three, 52), (.three, 72), (.five, 51), (.five, 36), (.thirteen, 2), (.thirteen, 9)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch06
