module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch01

def tasks : List PlaneTask := [(.three, 2), (.three, 6), (.three, 23), (.three, 24), (.three, 28), (.three, 35), (.three, 36), (.three, 41), (.three, 54), (.three, 57), (.three, 65), (.three, 73), (.five, 6), (.five, 18), (.five, 26), (.five, 29), (.five, 39), (.five, 46), (.five, 48), (.five, 52), (.five, 57), (.five, 67), (.five, 74), (.five, 78), (.five, 85), (.five, 91), (.thirteen, 9), (.thirteen, 23), (.thirteen, 25), (.thirteen, 30), (.thirteen, 42), (.thirteen, 45), (.thirteen, 87), (.thirteen, 88)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch01
