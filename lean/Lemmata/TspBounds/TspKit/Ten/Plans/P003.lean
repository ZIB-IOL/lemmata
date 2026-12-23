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
theorem checkPlans3 : Complete accept ⟨3298534883328,824633720832,1099511627776,274877906944⟩ :=
  (joinPlan ⟨3298534883328,824633720832,1099511627776,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨2748779069440,824633720832,549755813888,274877906944⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3848290697216,824633720832,549755813888,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨3848290697216,687194767360,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3573412790272,687194767360,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨3435973836800,687194767360,137438953472,137438953472⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨3710851743744,687194767360,137438953472,137438953472⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4123168604160,687194767360,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3985729650688,687194767360,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3985729650688,618475290624,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3917010173952,618475290624,68719476736,68719476736⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨4054449127424,618475290624,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨4054449127424,584115552256,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4054449127424,652835028992,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3985729650688,755914244096,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3917010173952,755914244096,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3882650435584,755914244096,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨3951369912320,755914244096,34359738368,68719476736⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4054449127424,755914244096,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨4020089389056,755914244096,34359738368,68719476736⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4088808865792,755914244096,34359738368,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4260607557632,687194767360,137438953472,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨4191888080896,687194767360,68719476736,137438953472⟩ (.branch false (.branch true (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4329327034368,687194767360,68719476736,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3848290697216,962072674304,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3573412790272,962072674304,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨3435973836800,962072674304,137438953472,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3710851743744,962072674304,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3710851743744,893353197568,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3642132267008,893353197568,68719476736,68719476736⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨3779571220480,893353197568,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨3779571220480,858993459200,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3779571220480,927712935936,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3710851743744,1030792151040,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3642132267008,1030792151040,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3779571220480,1030792151040,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3779571220480,996432412672,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3745211482112,996432412672,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3813930958848,996432412672,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3779571220480,1065151889408,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3745211482112,1065151889408,34359738368,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨3813930958848,1065151889408,34359738368,34359738368⟩ (.branch true (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨4123168604160,962072674304,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3985729650688,962072674304,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3985729650688,893353197568,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3917010173952,893353197568,68719476736,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3882650435584,893353197568,34359738368,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3865470566400,893353197568,17179869184,68719476736⟩ (.branch false (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3899830304768,893353197568,17179869184,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3951369912320,893353197568,34359738368,68719476736⟩ (.branch false (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4054449127424,893353197568,68719476736,68719476736⟩ (.branch true (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3985729650688,1030792151040,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3917010173952,1030792151040,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3882650435584,1030792151040,34359738368,68719476736⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3951369912320,1030792151040,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4054449127424,1030792151040,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4260607557632,962072674304,137438953472,137438953472⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
