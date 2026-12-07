module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch02

def tasks : List PlaneTask := [(.three, 2), (.three, 8), (.three, 21), (.three, 34), (.three, 48), (.three, 66), (.five, 31), (.thirteen, 13), (.thirteen, 58), (.thirteen, 49), (.thirteen, 77), (.five, 48), (.five, 56), (.five, 66), (.five, 70), (.five, 79), (.five, 84), (.five, 90)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch02
