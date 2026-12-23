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
theorem checkPlans21 : Complete accept ⟨3298534883328,3848290697216,1099511627776,549755813888⟩ :=
  (joinPlan ⟨3298534883328,3848290697216,1099511627776,549755813888⟩ true (by decide +kernel)
  (joinPlan ⟨2748779069440,3848290697216,549755813888,549755813888⟩ false (by decide +kernel)
  (joinPlan ⟨2748779069440,3573412790272,549755813888,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨2473901162496,3573412790272,274877906944,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨2473901162496,3435973836800,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨2336462209024,3435973836800,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨2336462209024,3367254360064,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2267742732288,3367254360064,68719476736,68719476736⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2405181685760,3367254360064,68719476736,68719476736⟩ (.branch true (.branch false (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2336462209024,3504693313536,137438953472,68719476736⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2611340115968,3435973836800,137438953472,137438953472⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2473901162496,3710851743744,274877906944,137438953472⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3023656976384,3573412790272,274877906944,274877906944⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2748779069440,4123168604160,549755813888,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨2473901162496,4123168604160,274877906944,274877906944⟩ (.branch false (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3023656976384,4123168604160,274877906944,274877906944⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3848290697216,3848290697216,549755813888,549755813888⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
