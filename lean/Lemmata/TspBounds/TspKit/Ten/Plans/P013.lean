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
theorem checkPlans13 : Complete accept ⟨3848290697216,2473901162496,549755813888,274877906944⟩ :=
  (joinPlan ⟨3848290697216,2473901162496,549755813888,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨3573412790272,2473901162496,274877906944,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨3435973836800,2473901162496,137438953472,274877906944⟩ (.branch false (.branch true (.branch false (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3710851743744,2473901162496,137438953472,274877906944⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4123168604160,2473901162496,274877906944,274877906944⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
