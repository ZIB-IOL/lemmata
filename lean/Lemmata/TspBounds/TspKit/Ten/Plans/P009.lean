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
theorem checkPlans9 : Complete accept ⟨2199023255552,1924145348608,2199023255552,274877906944⟩ :=
  (joinPlan ⟨2199023255552,1924145348608,2199023255552,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨1099511627776,1924145348608,1099511627776,274877906944⟩ (.branch true .leaf (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3298534883328,1924145348608,1099511627776,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨2748779069440,1924145348608,549755813888,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨2473901162496,1924145348608,274877906944,274877906944⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3023656976384,1924145348608,274877906944,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨3023656976384,1786706395136,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨2886218022912,1786706395136,137438953472,137438953472⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨3161095929856,1786706395136,137438953472,137438953472⟩ false (by decide +kernel)
  (coverPlan ⟨3161095929856,1717986918400,137438953472,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3161095929856,1855425871872,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3092376453120,1855425871872,68719476736,68719476736⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨3229815406592,1855425871872,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨3229815406592,1821066133504,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3229815406592,1889785610240,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3023656976384,2061584302080,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨2886218022912,2061584302080,137438953472,137438953472⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3161095929856,2061584302080,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3161095929856,1992864825344,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3092376453120,1992864825344,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨3229815406592,1992864825344,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3229815406592,1958505086976,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3195455668224,1958505086976,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3264175144960,1958505086976,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3229815406592,2027224563712,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3195455668224,2027224563712,34359738368,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3264175144960,2027224563712,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3161095929856,2130303778816,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3092376453120,2130303778816,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨3092376453120,2095944040448,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨3092376453120,2164663517184,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3229815406592,2130303778816,68719476736,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3195455668224,2130303778816,34359738368,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨3195455668224,2095944040448,34359738368,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3195455668224,2164663517184,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3264175144960,2130303778816,34359738368,68719476736⟩ (.branch true (.branch false (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3848290697216,1924145348608,549755813888,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨3573412790272,1924145348608,274877906944,274877906944⟩ false (by decide +kernel)
  (joinPlan ⟨3573412790272,1786706395136,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3435973836800,1786706395136,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3435973836800,1717986918400,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3367254360064,1717986918400,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3332894621696,1717986918400,34359738368,68719476736⟩ (.branch false (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3401614098432,1717986918400,34359738368,68719476736⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3504693313536,1717986918400,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3435973836800,1855425871872,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3367254360064,1855425871872,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3332894621696,1855425871872,34359738368,68719476736⟩ (.branch true (.branch false (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3401614098432,1855425871872,34359738368,68719476736⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3504693313536,1855425871872,68719476736,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3710851743744,1786706395136,137438953472,137438953472⟩ (.branch true (.branch true (.branch false (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3573412790272,2061584302080,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3435973836800,2061584302080,137438953472,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨3367254360064,2061584302080,68719476736,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3367254360064,1992864825344,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3332894621696,1992864825344,34359738368,68719476736⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3401614098432,1992864825344,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) .leaf) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3367254360064,2130303778816,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3504693313536,2061584302080,68719476736,137438953472⟩ (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3710851743744,2061584302080,137438953472,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨4123168604160,1924145348608,274877906944,274877906944⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
