module

public import Lemmata.GF128Rank.ClosedChecks.PlaneBatchIndex
public import Lemmata.GF128Rank.ClosedChecks.PlanesProof

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem batches_cover : coversPlaneTasks checkedPlaneBatches.flatten = true := by
  decide +kernel

theorem planeCatalogue : ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a,
    Rank13StarCertificate ExcludesStar13 a t :=
  planeCatalogue_of_tasks batches_cover checkedPlaneBatches_check

theorem excludesZero : Rank13ZeroFibreExclusion := rank13ZeroFibreExclusion_of_full_catalogue planeCatalogue

theorem excludes13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2] :=
  rank13Exclusion_of_catalogue planeCatalogue

theorem checkedRank14 : TypeThreeCheckedBoxes ∧ TypeFiveCheckedBoxes :=
  planeRank14_of_tasks batches_cover checkedPlaneBatches_check

end Lemmata.GF128Rank.ClosedChecks
