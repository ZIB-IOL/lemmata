module

public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute
public meta import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch07

def tasks : List PlaneTask := [(.three, 4), (.three, 5), (.three, 14), (.three, 17), (.three, 22), (.three, 51), (.three, 61), (.three, 64), (.three, 70), (.three, 76), (.five, 3), (.five, 25), (.five, 27), (.five, 28), (.five, 31), (.five, 38), (.five, 43), (.five, 50), (.five, 61), (.five, 62), (.five, 76), (.five, 83), (.five, 89), (.thirteen, 5), (.thirteen, 8), (.thirteen, 10), (.thirteen, 11), (.thirteen, 12), (.thirteen, 14), (.thirteen, 15), (.thirteen, 27), (.thirteen, 38), (.thirteen, 70), (.thirteen, 71), (.thirteen, 73), (.thirteen, 78)]

set_option maxHeartbeats 0 in
theorem checked : tasks.all PlaneTask.check = true := by native_decide

end Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch07
