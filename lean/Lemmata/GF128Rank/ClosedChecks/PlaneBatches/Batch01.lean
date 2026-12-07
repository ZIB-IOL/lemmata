module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch01

def tasks : List PlaneTask := [(.three, 1), (.three, 7), (.three, 20), (.three, 33), (.three, 47), (.three, 65), (.five, 4), (.thirteen, 79), (.thirteen, 44), (.thirteen, 81), (.thirteen, 68), (.thirteen, 60)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch01
