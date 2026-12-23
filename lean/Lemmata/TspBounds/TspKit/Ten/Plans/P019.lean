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
theorem checkPlans19 : Complete accept ⟨1099511627776,3710851743744,1099511627776,137438953472⟩ :=
  (joinPlan ⟨1099511627776,3710851743744,1099511627776,137438953472⟩ false (by decide +kernel)
  (joinPlan ⟨1099511627776,3642132267008,1099511627776,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨549755813888,3642132267008,549755813888,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨1649267441664,3642132267008,549755813888,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨1649267441664,3607772528640,549755813888,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1374389534720,3607772528640,274877906944,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1236950581248,3607772528640,137438953472,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1511828488192,3607772528640,137438953472,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1924145348608,3607772528640,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1786706395136,3607772528640,137438953472,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1717986918400,3607772528640,68719476736,34359738368⟩ false (by decide +kernel)
  (joinPlan ⟨1717986918400,3590592659456,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨1683627180032,3590592659456,34359738368,17179869184⟩ (.branch true (.branch false .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1752346656768,3590592659456,34359738368,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch false .leaf (.branch true .leaf .leaf))) (.branch true (.branch false (.branch false .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1717986918400,3624952397824,68719476736,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨1683627180032,3624952397824,34359738368,17179869184⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel))
  (joinPlan ⟨1752346656768,3624952397824,34359738368,17179869184⟩ true (by decide +kernel)
  (coverPlan ⟨1735166787584,3624952397824,17179869184,17179869184⟩ (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1769526525952,3624952397824,17179869184,17179869184⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1855425871872,3607772528640,68719476736,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1821066133504,3607772528640,34359738368,34359738368⟩ (.branch false (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨1889785610240,3607772528640,34359738368,34359738368⟩ (.branch true (.branch true .leaf .leaf) .leaf) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2061584302080,3607772528640,137438953472,34359738368⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1649267441664,3676492005376,549755813888,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1374389534720,3676492005376,274877906944,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1236950581248,3676492005376,137438953472,34359738368⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch true (.branch false .leaf .leaf) (.branch true .leaf .leaf))))) (by decide +kernel))
  (joinPlan ⟨1511828488192,3676492005376,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1443109011456,3676492005376,68719476736,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch true (.branch false .leaf (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel))
  (coverPlan ⟨1580547964928,3676492005376,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1924145348608,3676492005376,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1786706395136,3676492005376,137438953472,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1717986918400,3676492005376,68719476736,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨1717986918400,3659312136192,68719476736,17179869184⟩ (.branch true (.branch true (.branch true .leaf .leaf) (.branch true .leaf (.branch false .leaf .leaf))) (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf))) (by decide +kernel))
  (coverPlan ⟨1717986918400,3693671874560,68719476736,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf .leaf) (.branch false .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨1855425871872,3676492005376,68719476736,34359738368⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨2061584302080,3676492005376,137438953472,34359738368⟩ (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1099511627776,3779571220480,1099511627776,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨549755813888,3779571220480,549755813888,68719476736⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true .leaf (.branch true .leaf (.branch true .leaf .leaf)))) (by decide +kernel))
  (joinPlan ⟨1649267441664,3779571220480,549755813888,68719476736⟩ true (by decide +kernel)
  (joinPlan ⟨1374389534720,3779571220480,274877906944,68719476736⟩ false (by decide +kernel)
  (joinPlan ⟨1374389534720,3745211482112,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1236950581248,3745211482112,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1168231104512,3745211482112,68719476736,34359738368⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (joinPlan ⟨1305670057984,3745211482112,68719476736,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨1305670057984,3728031612928,68719476736,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel))
  (coverPlan ⟨1305670057984,3762391351296,68719476736,17179869184⟩ (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch true (.branch true .leaf (.branch false .leaf .leaf)) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1511828488192,3745211482112,137438953472,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1443109011456,3745211482112,68719476736,34359738368⟩ false (by decide +kernel)
  (coverPlan ⟨1443109011456,3728031612928,68719476736,17179869184⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch true .leaf .leaf) .leaf)) (by decide +kernel))
  (coverPlan ⟨1443109011456,3762391351296,68719476736,17179869184⟩ (.branch true (.branch true (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨1580547964928,3745211482112,68719476736,34359738368⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1374389534720,3813930958848,274877906944,34359738368⟩ true (by decide +kernel)
  (joinPlan ⟨1236950581248,3813930958848,137438953472,34359738368⟩ true (by decide +kernel)
  (coverPlan ⟨1168231104512,3813930958848,68719476736,34359738368⟩ (.branch true .leaf (.branch true .leaf .leaf)) (by decide +kernel))
  (coverPlan ⟨1305670057984,3813930958848,68719476736,34359738368⟩ (.branch false (.branch true (.branch true .leaf .leaf) (.branch false (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf))) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (coverPlan ⟨1511828488192,3813930958848,137438953472,34359738368⟩ (.branch true (.branch true (.branch false (.branch true (.branch false .leaf .leaf) .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false .leaf .leaf) .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨1924145348608,3779571220480,274877906944,68719476736⟩ true (by decide +kernel)
  (coverPlan ⟨1786706395136,3779571220480,137438953472,68719476736⟩ (.branch true (.branch false (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (.branch true .leaf .leaf)) (.branch true (.branch false (.branch true .leaf .leaf) .leaf) (.branch true .leaf .leaf))) (by decide +kernel))
  (coverPlan ⟨2061584302080,3779571220480,137438953472,68719476736⟩ (.branch true (.branch true .leaf .leaf) (.branch true .leaf .leaf)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
