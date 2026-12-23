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
theorem checkPlans4 : Complete accept ⟨1099511627776,1374389534720,1099511627776,274877906944⟩ :=
  (coverPlan ⟨1099511627776,1374389534720,1099511627776,274877906944⟩ (.branch true .leaf (.branch true .leaf (.branch true .leaf .leaf))) (by decide +kernel))
end Prism.Strata.Shared
