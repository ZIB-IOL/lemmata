module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch03

def tasks : List PlaneTask := [(.three, 3), (.three, 9), (.three, 22), (.three, 35), (.three, 49), (.three, 67), (.five, 45), (.five, 74), (.thirteen, 83), (.thirteen, 65), (.thirteen, 85)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch03
