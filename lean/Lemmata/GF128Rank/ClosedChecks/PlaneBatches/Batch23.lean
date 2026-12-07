module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch23

def tasks : List PlaneTask := [(.five, 3), (.three, 83), (.five, 71), (.five, 52), (.thirteen, 70), (.thirteen, 30), (.thirteen, 5), (.five, 68), (.five, 76), (.five, 81), (.five, 86), (.thirteen, 74), (.thirteen, 47), (.thirteen, 39)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch23
