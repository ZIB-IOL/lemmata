module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch25

def tasks : List PlaneTask := [(.five, 17), (.three, 85), (.five, 12), (.thirteen, 53), (.thirteen, 62), (.thirteen, 52), (.thirteen, 29), (.thirteen, 72), (.five, 55), (.five, 61), (.five, 69), (.five, 77), (.five, 82), (.five, 88)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch25
