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
theorem checkPlans12 : Complete accept ⟨2748779069440,2611340115968,549755813888,137438953472⟩ :=
  (joinPlan ⟨2748779069440,2611340115968,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨2473901162496,2611340115968,274877906944,137438953472⟩ true (by decide +kernel)
  (coverPlan ⟨2336462209024,2611340115968,137438953472,137438953472⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2611340115968,2611340115968,137438953472,137438953472⟩ false (by decide +kernel)
  (coverPlan ⟨2611340115968,2542620639232,137438953472,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨2611340115968,2680059592704,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2542620639232,2680059592704,68719476736,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2680059592704,2680059592704,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨2680059592704,2645699854336,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2680059592704,2714419331072,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2645699854336,2714419331072,34359738368,34359738368⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨2714419331072,2714419331072,34359738368,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3023656976384,2611340115968,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨3023656976384,2542620639232,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2886218022912,2542620639232,137438953472,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2886218022912,2508260900864,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2817498546176,2508260900864,68719476736,34359738368⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨2954937499648,2508260900864,68719476736,34359738368⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2886218022912,2576980377600,137438953472,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨2817498546176,2576980377600,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2783138807808,2576980377600,34359738368,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2851858284544,2576980377600,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2851858284544,2559800508416,34359738368,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2851858284544,2594160246784,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2954937499648,2576980377600,68719476736,34359738368⟩ (.branch true (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3161095929856,2542620639232,137438953472,68719476736⟩ (.branch true (.branch true (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3023656976384,2680059592704,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2886218022912,2680059592704,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2817498546176,2680059592704,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2817498546176,2645699854336,68719476736,34359738368⟩ false (by decide +kernel)
  (joinPlan ⟨2817498546176,2628519985152,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2783138807808,2628519985152,34359738368,17179869184⟩ (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2851858284544,2628519985152,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2817498546176,2662879723520,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2783138807808,2662879723520,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2851858284544,2662879723520,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2817498546176,2714419331072,68719476736,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨2783138807808,2714419331072,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2783138807808,2697239461888,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2783138807808,2731599200256,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2851858284544,2714419331072,34359738368,34359738368⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2954937499648,2680059592704,68719476736,68719476736⟩ (.branch true (.branch false (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3161095929856,2680059592704,137438953472,68719476736⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
