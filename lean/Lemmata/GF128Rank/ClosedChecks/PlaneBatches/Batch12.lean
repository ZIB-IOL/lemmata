module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch12

def tasks : List PlaneTask := [(.five, 16), (.three, 18), (.three, 31), (.three, 44), (.three, 59), (.three, 82), (.five, 64), (.five, 50), (.thirteen, 61), (.thirteen, 32), (.thirteen, 21)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch12
