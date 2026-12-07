module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch05

def tasks : List PlaneTask := [(.three, 8), (.three, 19), (.three, 30), (.three, 37), (.three, 38), (.three, 44), (.three, 46), (.three, 59), (.three, 63), (.three, 79), (.three, 80), (.three, 88), (.five, 22), (.five, 30), (.five, 33), (.five, 34), (.five, 35), (.five, 47), (.five, 56), (.five, 59), (.five, 70), (.five, 81), (.five, 92), (.thirteen, 0), (.thirteen, 4), (.thirteen, 16), (.thirteen, 34), (.thirteen, 52), (.thirteen, 54), (.thirteen, 81)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch05
