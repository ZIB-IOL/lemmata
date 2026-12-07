module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch14

def tasks : List PlaneTask := [(.five, 0), (.three, 56), (.three, 78), (.five, 29), (.five, 24), (.thirteen, 43), (.thirteen, 23), (.thirteen, 88), (.thirteen, 1)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch14
