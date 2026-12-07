module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch13

def tasks : List PlaneTask := [(.five, 39), (.three, 45), (.three, 62), (.three, 88), (.five, 43), (.thirteen, 56), (.thirteen, 78), (.thirteen, 24), (.thirteen, 90)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch13
