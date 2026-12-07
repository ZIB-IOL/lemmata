module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch02

def tasks : List PlaneTask := [(.three, 3), (.three, 13), (.three, 18), (.three, 21), (.three, 26), (.three, 31), (.three, 39), (.three, 55), (.three, 72), (.three, 81), (.five, 5), (.five, 14), (.five, 17), (.five, 20), (.five, 40), (.five, 44), (.five, 55), (.five, 63), (.five, 65), (.five, 69), (.five, 71), (.five, 80), (.five, 87), (.thirteen, 1), (.thirteen, 2), (.thirteen, 6), (.thirteen, 7), (.thirteen, 26), (.thirteen, 33), (.thirteen, 36), (.thirteen, 47), (.thirteen, 48), (.thirteen, 56), (.thirteen, 74), (.thirteen, 77), (.thirteen, 80), (.thirteen, 84)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch02
