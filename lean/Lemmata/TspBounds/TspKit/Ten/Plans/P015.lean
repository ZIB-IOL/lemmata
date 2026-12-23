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
theorem checkPlans15 : Complete accept ⟨2748779069440,2886218022912,549755813888,137438953472⟩ :=
  (joinPlan ⟨2748779069440,2886218022912,549755813888,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨2473901162496,2886218022912,274877906944,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨2473901162496,2817498546176,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2336462209024,2817498546176,137438953472,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2611340115968,2817498546176,137438953472,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2611340115968,2783138807808,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2542620639232,2783138807808,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2680059592704,2783138807808,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2645699854336,2783138807808,34359738368,34359738368⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨2714419331072,2783138807808,34359738368,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch false .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2611340115968,2851858284544,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2542620639232,2851858284544,68719476736,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2680059592704,2851858284544,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2473901162496,2954937499648,274877906944,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2336462209024,2954937499648,137438953472,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨2267742732288,2954937499648,68719476736,68719476736⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨2405181685760,2954937499648,68719476736,68719476736⟩ false (by decide +kernel)
  (coverPlan ⟨2405181685760,2920577761280,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨2405181685760,2989297238016,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2370821947392,2989297238016,34359738368,34359738368⟩ (.branch true .leaf (.branch false .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨2439541424128,2989297238016,34359738368,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2611340115968,2954937499648,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2542620639232,2954937499648,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2542620639232,2920577761280,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2508260900864,2920577761280,34359738368,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨2576980377600,2920577761280,34359738368,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true (.branch true .leaf .leaf) .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2542620639232,2989297238016,68719476736,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨2508260900864,2989297238016,34359738368,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨2508260900864,2972117368832,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨2508260900864,3006477107200,34359738368,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨2491081031680,3006477107200,17179869184,17179869184⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2525440770048,3006477107200,17179869184,17179869184⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2576980377600,2989297238016,34359738368,34359738368⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2680059592704,2954937499648,68719476736,68719476736⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨3023656976384,2886218022912,274877906944,137438953472⟩ true (by decide +kernel)
  (joinPlan ⟨2886218022912,2886218022912,137438953472,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨2886218022912,2817498546176,137438953472,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨2817498546176,2817498546176,68719476736,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨2817498546176,2783138807808,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨2783138807808,2783138807808,34359738368,34359738368⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2851858284544,2783138807808,34359738368,34359738368⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2817498546176,2851858284544,68719476736,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2954937499648,2817498546176,68719476736,68719476736⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2886218022912,2954937499648,137438953472,68719476736⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨3161095929856,2886218022912,137438953472,137438953472⟩ (.branch true (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
