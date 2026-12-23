module

public import Lemmata.TspBounds.TspKit.PrismGainMoment

@[expose] public section

namespace Lemmata.TspBounds

/-! The budget for the marked theorem. The unrelated lower endpoint
has its own independent price certificate in the original archive. -/
noncomputable section
namespace Prism.Strata
open TspKit Real Gain
set_option maxHeartbeats 1300000

def markedSaving : ℝ := 0.507774
def markedGoal : ℝ := 1.03504016

lemma marked_slack :
    markedSaving + 0.00000012 ≤ 2/3*log 2 + 0.045676 := by
  unfold markedSaving
  linarith only [Real.log_two_gt_d9]

lemma marked_budget : Budget markedSaving markedGoal := by
  norm_num [Budget,markedSaving,markedGoal,cheapSide,dearSide,limit,side,F,size]

end Prism.Strata
