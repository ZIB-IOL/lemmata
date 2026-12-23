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
theorem checkPlans1 : Complete accept ⟨1099511627776,549755813888,1099511627776,549755813888⟩ :=
  (coverPlan ⟨1099511627776,549755813888,1099511627776,549755813888⟩ (.branch true .leaf (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
end Prism.Strata.Shared
