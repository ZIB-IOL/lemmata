module

public import Lemmata.TspBounds.TspKit.Ten.Menu
public import Lemmata.TspBounds.TspKit.Ten.Adaptive

@[expose] public section

namespace Lemmata.TspBounds

namespace Prism.Strata.Shared
open Chart.Divide
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checkPlans6 : Complete accept ⟨3573412790272,1236950581248,274877906944,137438953472⟩ :=
  (joinPlan ⟨3573412790272,1236950581248,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3435973836800,1236950581248,137438953472,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨3367254360064,1236950581248,68719476736,137438953472⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨3504693313536,1236950581248,68719476736,137438953472⟩ (.branch false (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3710851743744,1236950581248,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3710851743744,1168231104512,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3642132267008,1168231104512,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3607772528640,1168231104512,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3676492005376,1168231104512,34359738368,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨3676492005376,1133871366144,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3676492005376,1202590842880,34359738368,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3659312136192,1202590842880,17179869184,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3693671874560,1202590842880,17179869184,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3779571220480,1168231104512,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3779571220480,1133871366144,68719476736,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨3745211482112,1133871366144,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨3745211482112,1116691496960,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3745211482112,1151051235328,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3813930958848,1133871366144,34359738368,34359738368⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3779571220480,1202590842880,68719476736,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨3745211482112,1202590842880,34359738368,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3728031612928,1202590842880,17179869184,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf (.branch false .leaf .leaf))) (.branch false (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3762391351296,1202590842880,17179869184,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3813930958848,1202590842880,34359738368,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3710851743744,1305670057984,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3642132267008,1305670057984,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3642132267008,1271310319616,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3607772528640,1271310319616,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3676492005376,1271310319616,34359738368,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3659312136192,1271310319616,17179869184,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3693671874560,1271310319616,17179869184,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf (.branch false .leaf .leaf))) (.branch false (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3642132267008,1340029796352,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3607772528640,1340029796352,34359738368,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3676492005376,1340029796352,34359738368,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3659312136192,1340029796352,17179869184,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3693671874560,1340029796352,17179869184,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3779571220480,1305670057984,68719476736,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3745211482112,1305670057984,34359738368,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨3745211482112,1271310319616,34359738368,34359738368⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨3745211482112,1340029796352,34359738368,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3813930958848,1305670057984,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
