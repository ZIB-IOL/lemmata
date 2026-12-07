module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch00

def tasks : List PlaneTask := [(.three, 7), (.three, 15), (.three, 42), (.three, 50), (.three, 56), (.three, 58), (.three, 68), (.three, 69), (.three, 77), (.three, 82), (.three, 84), (.three, 87), (.five, 1), (.five, 7), (.five, 9), (.five, 11), (.five, 13), (.five, 23), (.five, 36), (.five, 41), (.five, 64), (.thirteen, 18), (.thirteen, 29), (.thirteen, 31), (.thirteen, 41), (.thirteen, 43), (.thirteen, 44), (.thirteen, 49), (.thirteen, 50), (.thirteen, 67), (.thirteen, 85), (.thirteen, 86), (.thirteen, 91)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch00
