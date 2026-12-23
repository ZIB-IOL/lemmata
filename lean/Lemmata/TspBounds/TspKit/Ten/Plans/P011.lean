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
theorem checkPlans11 : Complete accept ⟨2748779069440,2336462209024,549755813888,137438953472⟩ :=
  (joinPlan ⟨2748779069440,2336462209024,549755813888,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨2473901162496,2336462209024,274877906944,137438953472⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨3023656976384,2336462209024,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3023656976384,2267742732288,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2886218022912,2267742732288,137438953472,68719476736⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨3161095929856,2267742732288,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3092376453120,2267742732288,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3092376453120,2233382993920,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3058016714752,2233382993920,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3126736191488,2233382993920,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3092376453120,2302102470656,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3058016714752,2302102470656,34359738368,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3126736191488,2302102470656,34359738368,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3229815406592,2267742732288,68719476736,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨3195455668224,2267742732288,34359738368,68719476736⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3264175144960,2267742732288,34359738368,68719476736⟩ (.branch true (.branch true .leaf .leaf) .leaf) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3023656976384,2405181685760,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2886218022912,2405181685760,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2817498546176,2405181685760,68719476736,68719476736⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2954937499648,2405181685760,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨2954937499648,2370821947392,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2954937499648,2439541424128,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3161095929856,2405181685760,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨3092376453120,2405181685760,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨3092376453120,2370821947392,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨3058016714752,2370821947392,34359738368,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨3126736191488,2370821947392,34359738368,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3092376453120,2439541424128,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3229815406592,2405181685760,68719476736,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
