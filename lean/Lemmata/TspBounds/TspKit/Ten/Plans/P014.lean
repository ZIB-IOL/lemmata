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
theorem checkPlans14 : Complete accept ⟨1099511627776,3023656976384,1099511627776,274877906944⟩ :=
  (joinPlan ⟨1099511627776,3023656976384,1099511627776,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨1099511627776,2886218022912,1099511627776,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨549755813888,2886218022912,549755813888,137438953472⟩ (.branch true .leaf .leaf) (by decide +kernel))
  (coverPlan ⟨1649267441664,2886218022912,549755813888,137438953472⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch false .leaf .leaf) (.branch true .leaf .leaf))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1099511627776,3161095929856,1099511627776,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨549755813888,3161095929856,549755813888,137438953472⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨1649267441664,3161095929856,549755813888,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨1374389534720,3161095929856,274877906944,137438953472⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨1924145348608,3161095929856,274877906944,137438953472⟩ false (by decide +kernel)
  (coverPlan ⟨1924145348608,3092376453120,274877906944,68719476736⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨1924145348608,3229815406592,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨1786706395136,3229815406592,137438953472,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨2061584302080,3229815406592,137438953472,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨2061584302080,3195455668224,137438953472,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2061584302080,3264175144960,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1992864825344,3264175144960,68719476736,34359738368⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨2130303778816,3264175144960,68719476736,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
