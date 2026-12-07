module

public import Lemmata.GF128Rank.FinalCutSearch
public import Lemmata.GF128Rank.CutChecks.Representatives
public import Lemmata.GF128Rank.FinalLiftNative.Batch0
public import Lemmata.GF128Rank.FinalLiftNative.Batch1
public import Lemmata.GF128Rank.FinalLiftNative.Batch2
public import Lemmata.GF128Rank.FinalLiftNative.Batch3
public import Lemmata.GF128Rank.FinalLiftNative.Batch4
public import Lemmata.GF128Rank.FinalLiftNative.Batch5
public import Lemmata.GF128Rank.FinalLiftNative.Batch6
public import Lemmata.GF128Rank.FinalLiftNative.Batch7

@[expose] public section

namespace Lemmata.GF128Rank.FinalLiftNative

private def tasks : List FinalLiftTask := Batch0.tasks ++ Batch1.tasks ++ Batch2.tasks ++ Batch3.tasks ++ Batch4.tasks ++ Batch5.tasks ++ Batch6.tasks ++ Batch7.tasks

theorem coverage : FinalLiftCoverage CutChecks.representatives13 := by
  change FinalLiftCoverage (tasks.map FinalLiftTask.residual)
  apply finalLiftCoverage_of_tasks
  simp only [tasks, List.all_append, Batch0.checked, Batch1.checked, Batch2.checked, Batch3.checked, Batch4.checked, Batch5.checked, Batch6.checked, Batch7.checked,
    Bool.and_self]

end Lemmata.GF128Rank.FinalLiftNative
