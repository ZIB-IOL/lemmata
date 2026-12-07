module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch24

def tasks : List PlaneTask := [(.five, 15), (.three, 84), (.five, 5), (.thirteen, 64), (.thirteen, 8), (.thirteen, 34), (.thirteen, 14), (.thirteen, 82)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch24
