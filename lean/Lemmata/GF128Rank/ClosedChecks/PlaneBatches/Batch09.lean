module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch09

def tasks : List PlaneTask := [(.five, 14), (.three, 15), (.three, 28), (.three, 41), (.three, 55), (.three, 77), (.five, 73), (.five, 49), (.thirteen, 3), (.thirteen, 50), (.thirteen, 31)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch09
