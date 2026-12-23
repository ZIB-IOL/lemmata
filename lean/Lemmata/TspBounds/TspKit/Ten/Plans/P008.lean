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
theorem checkPlans8 : Complete accept ⟨4123168604160,1374389534720,274877906944,274877906944⟩ :=
  (joinPlan ⟨4123168604160,1374389534720,274877906944,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨3985729650688,1374389534720,137438953472,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨3985729650688,1236950581248,137438953472,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨3917010173952,1236950581248,68719476736,137438953472⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨4054449127424,1236950581248,68719476736,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3985729650688,1511828488192,137438953472,137438953472⟩ (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4260607557632,1374389534720,137438953472,274877906944⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
