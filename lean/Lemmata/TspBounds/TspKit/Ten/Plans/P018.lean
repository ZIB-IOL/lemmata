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
theorem checkPlans18 : Complete accept ⟨1099511627776,3435973836800,1099511627776,137438953472⟩ :=
  (joinPlan ⟨1099511627776,3435973836800,1099511627776,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨549755813888,3435973836800,549755813888,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨1649267441664,3435973836800,549755813888,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨1649267441664,3367254360064,549755813888,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨1374389534720,3367254360064,274877906944,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨1924145348608,3367254360064,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨1786706395136,3367254360064,137438953472,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2061584302080,3367254360064,137438953472,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2061584302080,3332894621696,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1992864825344,3332894621696,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2130303778816,3332894621696,68719476736,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2130303778816,3315714752512,68719476736,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2130303778816,3350074490880,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2095944040448,3350074490880,34359738368,17179869184⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨2164663517184,3350074490880,34359738368,17179869184⟩ (.branch true (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2061584302080,3401614098432,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1992864825344,3401614098432,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2130303778816,3401614098432,68719476736,34359738368⟩ false (by decide +kernel)
  (joinPlan ⟨2130303778816,3384434229248,68719476736,17179869184⟩ true (by decide +kernel)
  (joinPlan ⟨2095944040448,3384434229248,34359738368,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2078764171264,3384434229248,17179869184,17179869184⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2113123909632,3384434229248,17179869184,17179869184⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2164663517184,3384434229248,34359738368,17179869184⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2130303778816,3418793967616,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2095944040448,3418793967616,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel))
  (coverPlan ⟨2164663517184,3418793967616,34359738368,17179869184⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1649267441664,3504693313536,549755813888,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨1374389534720,3504693313536,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨1236950581248,3504693313536,137438953472,68719476736⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨1511828488192,3504693313536,137438953472,68719476736⟩ (.branch false (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1924145348608,3504693313536,274877906944,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨1924145348608,3470333575168,274877906944,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1786706395136,3470333575168,137438953472,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2061584302080,3470333575168,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1992864825344,3470333575168,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨2130303778816,3470333575168,68719476736,34359738368⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1924145348608,3539053051904,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1786706395136,3539053051904,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1717986918400,3539053051904,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch false (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))))) (by decide +kernel))
  (coverPlan ⟨1855425871872,3539053051904,68719476736,34359738368⟩ (.branch true (.branch false (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2061584302080,3539053051904,137438953472,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
