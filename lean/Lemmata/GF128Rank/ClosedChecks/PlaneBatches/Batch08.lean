module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch08

def tasks : List PlaneTask := [(.five, 7), (.three, 14), (.three, 27), (.three, 40), (.three, 54), (.three, 76), (.five, 46), (.five, 26), (.thirteen, 38), (.thirteen, 71), (.five, 78), (.five, 83), (.five, 89)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch08
