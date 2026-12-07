module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch04

def tasks : List PlaneTask := [(.three, 12), (.three, 29), (.three, 45), (.three, 48), (.three, 53), (.three, 66), (.three, 78), (.three, 83), (.three, 86), (.three, 89), (.three, 90), (.three, 92), (.five, 2), (.five, 16), (.five, 21), (.five, 45), (.five, 49), (.five, 60), (.five, 72), (.five, 73), (.five, 75), (.five, 82), (.five, 88), (.thirteen, 3), (.thirteen, 20), (.thirteen, 22), (.thirteen, 28), (.thirteen, 59), (.thirteen, 60), (.thirteen, 63), (.thirteen, 64), (.thirteen, 65), (.thirteen, 66), (.thirteen, 76), (.thirteen, 79), (.thirteen, 90)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch04
