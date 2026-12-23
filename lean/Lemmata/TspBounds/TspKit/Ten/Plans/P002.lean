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
theorem checkPlans2 : Complete accept ⟨3298534883328,274877906944,1099511627776,274877906944⟩ :=
  (joinPlan ⟨3298534883328,274877906944,1099511627776,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨2748779069440,274877906944,549755813888,274877906944⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3848290697216,274877906944,549755813888,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨3573412790272,274877906944,274877906944,274877906944⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨4123168604160,274877906944,274877906944,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨4123168604160,137438953472,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨3985729650688,137438953472,137438953472,137438953472⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨4260607557632,137438953472,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨4260607557632,68719476736,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨4191888080896,68719476736,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4329327034368,68719476736,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4260607557632,206158430208,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨4191888080896,206158430208,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨4329327034368,206158430208,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4123168604160,412316860416,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨4123168604160,343597383680,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3985729650688,343597383680,137438953472,68719476736⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨4260607557632,343597383680,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨4191888080896,343597383680,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨4157528342528,343597383680,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4226247819264,343597383680,34359738368,68719476736⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4329327034368,343597383680,68719476736,68719476736⟩ (.branch true (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4123168604160,481036337152,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3985729650688,481036337152,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3917010173952,481036337152,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨4054449127424,481036337152,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨4020089389056,481036337152,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4088808865792,481036337152,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4260607557632,481036337152,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨4191888080896,481036337152,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨4157528342528,481036337152,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4226247819264,481036337152,34359738368,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4329327034368,481036337152,68719476736,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
