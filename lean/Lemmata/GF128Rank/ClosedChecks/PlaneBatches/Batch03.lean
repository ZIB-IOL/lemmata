module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch03

def tasks : List PlaneTask := [(.three, 9), (.three, 10), (.three, 11), (.three, 20), (.three, 43), (.three, 49), (.three, 52), (.three, 62), (.three, 67), (.three, 71), (.three, 85), (.five, 0), (.five, 4), (.five, 8), (.five, 12), (.five, 19), (.five, 24), (.five, 51), (.five, 53), (.five, 54), (.five, 68), (.five, 79), (.five, 86), (.thirteen, 13), (.thirteen, 19), (.thirteen, 32), (.thirteen, 35), (.thirteen, 39), (.thirteen, 55), (.thirteen, 58), (.thirteen, 61), (.thirteen, 62), (.thirteen, 68), (.thirteen, 69), (.thirteen, 75), (.thirteen, 89)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch03
