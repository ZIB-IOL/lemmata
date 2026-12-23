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
theorem checkPlans0 : Complete accept ⟨2199023255552,-2199023255552,2199023255552,2199023255552⟩ :=
  (joinPlan ⟨2199023255552,-2199023255552,2199023255552,2199023255552⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,-3298534883328,2199023255552,1099511627776⟩ true (by decide +kernel)
  (coverPlan ⟨1099511627776,-3298534883328,1099511627776,1099511627776⟩ (.branch true .leaf (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3298534883328,-3298534883328,1099511627776,1099511627776⟩ false (by decide +kernel)
  (coverPlan ⟨3298534883328,-3848290697216,1099511627776,549755813888⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3298534883328,-2748779069440,1099511627776,549755813888⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2199023255552,-1099511627776,2199023255552,1099511627776⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,-1649267441664,2199023255552,549755813888⟩ true (by decide +kernel)
  (coverPlan ⟨1099511627776,-1649267441664,1099511627776,549755813888⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨3298534883328,-1649267441664,1099511627776,549755813888⟩ true (by decide +kernel)
  (coverPlan ⟨2748779069440,-1649267441664,549755813888,549755813888⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨3848290697216,-1649267441664,549755813888,549755813888⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2199023255552,-549755813888,2199023255552,549755813888⟩ true (by decide +kernel)
  (coverPlan ⟨1099511627776,-549755813888,1099511627776,549755813888⟩ (.branch true .leaf (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3298534883328,-549755813888,1099511627776,549755813888⟩ true (by decide +kernel)
  (coverPlan ⟨2748779069440,-549755813888,549755813888,549755813888⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨3848290697216,-549755813888,549755813888,549755813888⟩ false (by decide +kernel)
  (coverPlan ⟨3848290697216,-824633720832,549755813888,274877906944⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch false .leaf .leaf) (.branch true .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨3848290697216,-274877906944,549755813888,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨3573412790272,-274877906944,274877906944,274877906944⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨4123168604160,-274877906944,274877906944,274877906944⟩ true (by decide +kernel)
  (coverPlan ⟨3985729650688,-274877906944,137438953472,274877906944⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨4260607557632,-274877906944,137438953472,274877906944⟩ false (by decide +kernel)
  (coverPlan ⟨4260607557632,-412316860416,137438953472,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨4260607557632,-137438953472,137438953472,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨4191888080896,-137438953472,68719476736,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨4329327034368,-137438953472,68719476736,137438953472⟩ false (by decide +kernel)
  (coverPlan ⟨4329327034368,-206158430208,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨4329327034368,-68719476736,68719476736,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
