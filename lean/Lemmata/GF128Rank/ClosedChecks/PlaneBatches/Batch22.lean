module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch22

def tasks : List PlaneTask := [(.five, 30), (.three, 79), (.five, 27), (.thirteen, 17), (.thirteen, 67), (.thirteen, 59), (.thirteen, 11), (.thirteen, 36)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch22
