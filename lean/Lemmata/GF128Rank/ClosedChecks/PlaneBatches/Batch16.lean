module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch16

def tasks : List PlaneTask := [(.five, 21), (.three, 61), (.three, 87), (.five, 38), (.thirteen, 33), (.thirteen, 69), (.five, 42), (.five, 54), (.five, 60), (.five, 67), (.five, 75), (.five, 80), (.five, 85), (.five, 91)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch16
