module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch04

def tasks : List PlaneTask := [(.three, 4), (.three, 10), (.three, 23), (.three, 36), (.three, 50), (.three, 68), (.five, 20), (.five, 23), (.thirteen, 18), (.thirteen, 28), (.thirteen, 89), (.thirteen, 87)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch04
