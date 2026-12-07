module

public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch00
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch01
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch02
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch03
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch04
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch05
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch06
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch07

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks

def checkedPlaneBatches : List (List PlaneTask) := [
  PlaneBatches.Batch00.tasks,
  PlaneBatches.Batch01.tasks,
  PlaneBatches.Batch02.tasks,
  PlaneBatches.Batch03.tasks,
  PlaneBatches.Batch04.tasks,
  PlaneBatches.Batch05.tasks,
  PlaneBatches.Batch06.tasks,
  PlaneBatches.Batch07.tasks]

theorem checkedPlaneBatches_check : checkedPlaneBatches.flatten.all PlaneTask.check = true := by
  simp only [checkedPlaneBatches, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    PlaneBatches.Batch00.checked,
    PlaneBatches.Batch01.checked,
    PlaneBatches.Batch02.checked,
    PlaneBatches.Batch03.checked,
    PlaneBatches.Batch04.checked,
    PlaneBatches.Batch05.checked,
    PlaneBatches.Batch06.checked,
    PlaneBatches.Batch07.checked, Bool.and_self]

end Lemmata.GF128Rank.ClosedChecks
