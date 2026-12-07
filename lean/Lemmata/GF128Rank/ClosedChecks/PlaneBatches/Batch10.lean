module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch10

def tasks : List PlaneTask := [(.five, 22), (.three, 16), (.three, 29), (.three, 42), (.three, 57), (.three, 80), (.five, 62), (.five, 47), (.thirteen, 26), (.thirteen, 75), (.thirteen, 76)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch10
