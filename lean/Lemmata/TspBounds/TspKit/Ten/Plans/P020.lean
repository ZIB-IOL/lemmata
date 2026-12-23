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
theorem checkPlans20 : Complete accept ⟨1099511627776,4123168604160,1099511627776,274877906944⟩ :=
  (joinPlan ⟨1099511627776,4123168604160,1099511627776,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨1099511627776,3985729650688,1099511627776,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨549755813888,3985729650688,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨274877906944,3985729650688,274877906944,137438953472⟩ false (by decide +kernel)
  (coverPlan ⟨274877906944,3917010173952,274877906944,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf))) (by decide +kernel))
  (joinPlan ⟨274877906944,4054449127424,274877906944,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨274877906944,4020089389056,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨137438953472,4020089389056,137438953472,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨137438953472,4002909519872,137438953472,17179869184⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨137438953472,4037269258240,137438953472,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨68719476736,4037269258240,68719476736,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨206158430208,4037269258240,68719476736,17179869184⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨412316860416,4020089389056,137438953472,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) .leaf) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨274877906944,4088808865792,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨137438953472,4088808865792,137438953472,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨137438953472,4071628996608,137438953472,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨137438953472,4105988734976,137438953472,17179869184⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨412316860416,4088808865792,137438953472,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) .leaf) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨824633720832,3985729650688,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨687194767360,3985729650688,137438953472,137438953472⟩ (.branch true (.branch false .leaf .leaf) .leaf) (by decide +kernel))
  (coverPlan ⟨962072674304,3985729650688,137438953472,137438953472⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1649267441664,3985729650688,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨1374389534720,3985729650688,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨1374389534720,3917010173952,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨1236950581248,3917010173952,137438953472,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨1236950581248,3882650435584,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1168231104512,3882650435584,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1305670057984,3882650435584,68719476736,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1236950581248,3951369912320,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1168231104512,3951369912320,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1305670057984,3951369912320,68719476736,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨1511828488192,3917010173952,137438953472,68719476736⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) .leaf) (.branch true (.branch true .leaf .leaf) .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1374389534720,4054449127424,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨1236950581248,4054449127424,137438953472,68719476736⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1511828488192,4054449127424,137438953472,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨1924145348608,3985729650688,274877906944,137438953472⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1099511627776,4260607557632,1099511627776,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨549755813888,4260607557632,549755813888,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨549755813888,4191888080896,549755813888,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨274877906944,4191888080896,274877906944,68719476736⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨824633720832,4191888080896,274877906944,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨549755813888,4329327034368,549755813888,68719476736⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1649267441664,4260607557632,549755813888,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨1374389534720,4260607557632,274877906944,137438953472⟩ (.branch false (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1924145348608,4260607557632,274877906944,137438953472⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
