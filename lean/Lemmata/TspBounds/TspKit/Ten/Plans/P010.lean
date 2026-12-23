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
theorem checkPlans10 : Complete accept ⟨1099511627776,2473901162496,1099511627776,274877906944⟩ :=
  (joinPlan ⟨1099511627776,2473901162496,1099511627776,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨549755813888,2473901162496,549755813888,274877906944⟩ (.branch false .leaf (.branch false .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨1649267441664,2473901162496,549755813888,274877906944⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
