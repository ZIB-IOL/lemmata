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
theorem checkPlans17 : Complete accept ⟨3848290697216,3023656976384,549755813888,274877906944⟩ :=
  (coverPlan ⟨3848290697216,3023656976384,549755813888,274877906944⟩ (.branch true (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel))
end Prism.Strata.Shared
