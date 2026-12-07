module

public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch00
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch01
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch02
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch03
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch04
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch05
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch06
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch07
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch08
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch09
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch10
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch11
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch12
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch13
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch14
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch15
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch16
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch17
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch18
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch19
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch20
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch21
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch22
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch23
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch24
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch25
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch26
public import Lemmata.GF128Rank.ClosedChecks.PlaneBatches.Batch27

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
  PlaneBatches.Batch07.tasks,
  PlaneBatches.Batch08.tasks,
  PlaneBatches.Batch09.tasks,
  PlaneBatches.Batch10.tasks,
  PlaneBatches.Batch11.tasks,
  PlaneBatches.Batch12.tasks,
  PlaneBatches.Batch13.tasks,
  PlaneBatches.Batch14.tasks,
  PlaneBatches.Batch15.tasks,
  PlaneBatches.Batch16.tasks,
  PlaneBatches.Batch17.tasks,
  PlaneBatches.Batch18.tasks,
  PlaneBatches.Batch19.tasks,
  PlaneBatches.Batch20.tasks,
  PlaneBatches.Batch21.tasks,
  PlaneBatches.Batch22.tasks,
  PlaneBatches.Batch23.tasks,
  PlaneBatches.Batch24.tasks,
  PlaneBatches.Batch25.tasks,
  PlaneBatches.Batch26.tasks,
  PlaneBatches.Batch27.tasks]

theorem checkedPlaneBatches_check : checkedPlaneBatches.flatten.all PlaneTask.check = true := by
  simp only [checkedPlaneBatches, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    PlaneBatches.Batch00.checked,
    PlaneBatches.Batch01.checked,
    PlaneBatches.Batch02.checked,
    PlaneBatches.Batch03.checked,
    PlaneBatches.Batch04.checked,
    PlaneBatches.Batch05.checked,
    PlaneBatches.Batch06.checked,
    PlaneBatches.Batch07.checked,
    PlaneBatches.Batch08.checked,
    PlaneBatches.Batch09.checked,
    PlaneBatches.Batch10.checked,
    PlaneBatches.Batch11.checked,
    PlaneBatches.Batch12.checked,
    PlaneBatches.Batch13.checked,
    PlaneBatches.Batch14.checked,
    PlaneBatches.Batch15.checked,
    PlaneBatches.Batch16.checked,
    PlaneBatches.Batch17.checked,
    PlaneBatches.Batch18.checked,
    PlaneBatches.Batch19.checked,
    PlaneBatches.Batch20.checked,
    PlaneBatches.Batch21.checked,
    PlaneBatches.Batch22.checked,
    PlaneBatches.Batch23.checked,
    PlaneBatches.Batch24.checked,
    PlaneBatches.Batch25.checked,
    PlaneBatches.Batch26.checked,
    PlaneBatches.Batch27.checked,
    Bool.and_self]

end Lemmata.GF128Rank.ClosedChecks
