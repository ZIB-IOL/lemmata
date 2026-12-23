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
theorem checkPlans5 : Complete accept ⟨2748779069440,1374389534720,549755813888,274877906944⟩ :=
  (joinPlan ⟨2748779069440,1374389534720,549755813888,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨2473901162496,1374389534720,274877906944,274877906944⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨3023656976384,1374389534720,274877906944,274877906944⟩ false (by decide +kernel)
  (coverPlan ⟨3023656976384,1236950581248,274877906944,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3023656976384,1511828488192,274877906944,137438953472⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
