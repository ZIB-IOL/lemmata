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
theorem checkPlans16 : Complete accept ⟨2748779069440,3161095929856,549755813888,137438953472⟩ :=
  (joinPlan ⟨2748779069440,3161095929856,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨2473901162496,3161095929856,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨2473901162496,3092376453120,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2336462209024,3092376453120,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2267742732288,3092376453120,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2405181685760,3092376453120,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2405181685760,3058016714752,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2370821947392,3058016714752,34359738368,34359738368⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2439541424128,3058016714752,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2439541424128,3040836845568,34359738368,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2439541424128,3075196583936,34359738368,17179869184⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2405181685760,3126736191488,68719476736,34359738368⟩ false (by decide +kernel)
  (joinPlan ⟨2405181685760,3109556322304,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2370821947392,3109556322304,34359738368,17179869184⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2439541424128,3109556322304,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2405181685760,3143916060672,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2370821947392,3143916060672,34359738368,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨2439541424128,3143916060672,34359738368,17179869184⟩ (.branch true (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2611340115968,3092376453120,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2542620639232,3092376453120,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2542620639232,3058016714752,68719476736,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨2508260900864,3058016714752,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2508260900864,3040836845568,34359738368,17179869184⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨2508260900864,3075196583936,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2576980377600,3058016714752,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2542620639232,3126736191488,68719476736,34359738368⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2680059592704,3092376453120,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2473901162496,3229815406592,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2336462209024,3229815406592,137438953472,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2336462209024,3195455668224,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2267742732288,3195455668224,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2405181685760,3195455668224,68719476736,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨2370821947392,3195455668224,34359738368,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2353642078208,3195455668224,17179869184,34359738368⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2388001816576,3195455668224,17179869184,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2439541424128,3195455668224,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2439541424128,3178275799040,34359738368,17179869184⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨2439541424128,3212635537408,34359738368,17179869184⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2336462209024,3264175144960,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2267742732288,3264175144960,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2405181685760,3264175144960,68719476736,34359738368⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2611340115968,3229815406592,137438953472,68719476736⟩ (.branch true (.branch true (.branch false (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3023656976384,3161095929856,274877906944,137438953472⟩ (.branch true (.branch true (.branch false (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
