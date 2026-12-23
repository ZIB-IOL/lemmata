module

public import Lemmata.TspBounds.TspKit.Ten.Plans.P000
public import Lemmata.TspBounds.TspKit.Ten.Plans.P001
public import Lemmata.TspBounds.TspKit.Ten.Plans.P002
public import Lemmata.TspBounds.TspKit.Ten.Plans.P003
public import Lemmata.TspBounds.TspKit.Ten.Plans.P004
public import Lemmata.TspBounds.TspKit.Ten.Plans.P005
public import Lemmata.TspBounds.TspKit.Ten.Plans.P006
public import Lemmata.TspBounds.TspKit.Ten.Plans.P007
public import Lemmata.TspBounds.TspKit.Ten.Plans.P008
public import Lemmata.TspBounds.TspKit.Ten.Plans.P009
public import Lemmata.TspBounds.TspKit.Ten.Plans.P010
public import Lemmata.TspBounds.TspKit.Ten.Plans.P011
public import Lemmata.TspBounds.TspKit.Ten.Plans.P012
public import Lemmata.TspBounds.TspKit.Ten.Plans.P013
public import Lemmata.TspBounds.TspKit.Ten.Plans.P014
public import Lemmata.TspBounds.TspKit.Ten.Plans.P015
public import Lemmata.TspBounds.TspKit.Ten.Plans.P016
public import Lemmata.TspBounds.TspKit.Ten.Plans.P017
public import Lemmata.TspBounds.TspKit.Ten.Plans.P018
public import Lemmata.TspBounds.TspKit.Ten.Plans.P019
public import Lemmata.TspBounds.TspKit.Ten.Plans.P020
public import Lemmata.TspBounds.TspKit.Ten.Plans.P021

@[expose] public section

namespace Lemmata.TspBounds

namespace Prism.Strata.Shared
open Chart.Divide
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem allPlans : Complete accept Chart.root :=
  (joinPlan ⟨2199023255552,0,2199023255552,4398046511104⟩ false (by decide +kernel)
  checkPlans0
  (joinPlan ⟨2199023255552,2199023255552,2199023255552,2199023255552⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,1099511627776,2199023255552,1099511627776⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,549755813888,2199023255552,549755813888⟩ true (by decide +kernel)
  checkPlans1
  (joinPlan ⟨3298534883328,549755813888,1099511627776,549755813888⟩ false (by decide +kernel)
  checkPlans2
  checkPlans3 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2199023255552,1649267441664,2199023255552,549755813888⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,1374389534720,2199023255552,274877906944⟩ true (by decide +kernel)
  checkPlans4
  (joinPlan ⟨3298534883328,1374389534720,1099511627776,274877906944⟩ true (by decide +kernel)
  checkPlans5
  (joinPlan ⟨3848290697216,1374389534720,549755813888,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨3573412790272,1374389534720,274877906944,274877906944⟩ false (by decide +kernel)
  checkPlans6
  checkPlans7 (by decide +kernel) (by decide +kernel))
  checkPlans8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  checkPlans9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2199023255552,3298534883328,2199023255552,1099511627776⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,2748779069440,2199023255552,549755813888⟩ false (by decide +kernel)
  (joinPlan ⟨2199023255552,2473901162496,2199023255552,274877906944⟩ true (by decide +kernel)
  checkPlans10
  (joinPlan ⟨3298534883328,2473901162496,1099511627776,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨2748779069440,2473901162496,549755813888,274877906944⟩ false (by decide +kernel)
  checkPlans11
  checkPlans12 (by decide +kernel) (by decide +kernel))
  checkPlans13 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2199023255552,3023656976384,2199023255552,274877906944⟩ true (by decide +kernel)
  checkPlans14
  (joinPlan ⟨3298534883328,3023656976384,1099511627776,274877906944⟩ true (by decide +kernel)
  (joinPlan ⟨2748779069440,3023656976384,549755813888,274877906944⟩ false (by decide +kernel)
  checkPlans15
  checkPlans16 (by decide +kernel) (by decide +kernel))
  checkPlans17 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  (joinPlan ⟨2199023255552,3848290697216,2199023255552,549755813888⟩ true (by decide +kernel)
  (joinPlan ⟨1099511627776,3848290697216,1099511627776,549755813888⟩ false (by decide +kernel)
  (joinPlan ⟨1099511627776,3573412790272,1099511627776,274877906944⟩ false (by decide +kernel)
  checkPlans18
  checkPlans19 (by decide +kernel) (by decide +kernel))
  checkPlans20 (by decide +kernel) (by decide +kernel))
  checkPlans21 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
end Prism.Strata.Shared
