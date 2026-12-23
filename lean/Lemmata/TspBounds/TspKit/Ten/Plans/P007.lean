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
theorem checkPlans7 : Complete accept ⟨3573412790272,1511828488192,274877906944,137438953472⟩ :=
  (joinPlan ⟨3573412790272,1511828488192,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3573412790272,1443109011456,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3435973836800,1443109011456,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3367254360064,1443109011456,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨3504693313536,1443109011456,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3470333575168,1443109011456,34359738368,68719476736⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3539053051904,1443109011456,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3710851743744,1443109011456,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3642132267008,1443109011456,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3642132267008,1408749273088,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3607772528640,1408749273088,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨3676492005376,1408749273088,34359738368,34359738368⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3642132267008,1477468749824,68719476736,34359738368⟩ (.branch true (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3779571220480,1443109011456,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3573412790272,1580547964928,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3435973836800,1580547964928,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3367254360064,1580547964928,68719476736,68719476736⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3504693313536,1580547964928,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3470333575168,1580547964928,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨3539053051904,1580547964928,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3710851743744,1580547964928,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3642132267008,1580547964928,68719476736,68719476736⟩ (.branch true (.branch false (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨3779571220480,1580547964928,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) .leaf) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
