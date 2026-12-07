module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch06

def tasks : List PlaneTask := [(.three, 0), (.three, 1), (.three, 16), (.three, 25), (.three, 27), (.three, 32), (.three, 33), (.three, 34), (.three, 40), (.three, 47), (.three, 60), (.three, 74), (.three, 75), (.three, 91), (.five, 10), (.five, 15), (.five, 32), (.five, 37), (.five, 42), (.five, 58), (.five, 66), (.five, 77), (.five, 84), (.five, 90), (.thirteen, 17), (.thirteen, 21), (.thirteen, 24), (.thirteen, 37), (.thirteen, 40), (.thirteen, 46), (.thirteen, 51), (.thirteen, 53), (.thirteen, 57), (.thirteen, 72), (.thirteen, 82), (.thirteen, 83), (.thirteen, 92)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch06
