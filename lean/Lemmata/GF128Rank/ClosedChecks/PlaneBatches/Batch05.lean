module

public import Lemmata.GF128Rank.NativePlanes
public meta import Lemmata.GF128Rank.NativePlanes

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch05

def tasks : List PlaneTask := [(.three, 5), (.three, 11), (.three, 24), (.three, 37), (.three, 51), (.three, 69), (.five, 25), (.five, 65), (.thirteen, 51), (.thirteen, 25), (.thirteen, 0)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch05
