module

public import Lemmata.RiemannianMinMax.Proof.BestResponse
public import Lemmata.RiemannianMinMax.Proof.Gaps
public import Lemmata.RiemannianMinMax.Proof.Examples
public import Lemmata.RiemannianMinMax.Proof.ProjectedRate

public section

namespace Lemmata.RiemannianMinMax

-- DOCS_BEGIN_MAIN
/-- **Lemma 40.** The minimizing response is `L/μ`-Lipschitz. -/
theorem min_response_dist_le : MinResponseDist := Proof.min_response_dist

/-- **Lemma 40.** The maximizing response is `L/μ`-Lipschitz. -/
theorem max_response_dist_le : MaxResponseDist := Proof.max_response_dist

/-- **Lemmas 36 and 40.** A finite upper value inherits the strong convexity of the slices. -/
theorem upper_value_strongly_convex : UpperValueStronglyConvex := Proof.upper_value_strongly_convex

/-- **Lemma 40.** A finite lower value inherits the strong concavity of the slices. -/
theorem lower_value_strongly_concave : LowerValueStronglyConcave := Proof.lower_value_strongly_concave

/-- **Lemma 36, attainment.** A nonempty compact superlevel set suffices for this slice. -/
theorem upper_value_attained : UpperValueAttained := Proof.upper_value_attained

/-- Sup-compactness at one slice does not guarantee attainment on other slices. -/
theorem one_slice_sup_compact_counterexample : OneSliceSupCompactCounterexample :=
  Proof.one_slice_sup_compact_counterexample

/-- **Lemma 11(i).** The duality gap splits into two nonnegative one-sided gaps. -/
theorem gap_decomposition : GapDecomposition := Proof.gap_decomposition

/-- A bound on the gap is equivalent to the two-sided approximate saddle condition. -/
theorem approx_saddle_iff_gap : ApproxSaddleIffGap := Proof.approx_saddle_iff_gap

/-- **Lemma 11(ii).** The one-sided gaps bound the squared distances to a saddle point. -/
theorem gap_controls_distance : GapControlsDistance := Proof.gap_controls_distance

/-- **Lemma 11(iii).** One small gap and one accurate response bound both distances. -/
theorem approx_min_response_distance : ApproxMinResponseDistance := Proof.approx_min_response_distance

/-- **Lemma 11(iv).** The distances to a saddle point bound the gap under slice Lipschitz bounds
and response sensitivity estimates. -/
theorem distance_controls_gap : DistanceControlsGap := Proof.distance_controls_gap

/-- The projected step comparison includes the squared projection residual. -/
theorem prgd_step_model : PRGDStepModel := Proof.projected_step_model

/-- **Lemma 25.** The warm-start bound depends on the unprojected displacement. -/
theorem prgd_warm_start : PRGDWarmStart := Proof.projected_step_gap

/-- **Proposition 6.** A projected round contracts by `1 - min{1, η μ/ζ_R}`. -/
theorem prgd_step_contract : PRGDStepContract := Proof.projected_step_contract

/-- **Proposition 6.** The finite-horizon geometric rate, from either gap or distance. -/
theorem prgd_rate : PRGDRate := Proof.prgd_run_rate

/-- **Proposition 6.** Two sufficient iteration budgets for a given accuracy. -/
theorem prgd_accuracy : PRGDAccuracy := Proof.prgd_run_accuracy

/-- A radius bound from the initial gradient, the feasible radius and gradient Lipschitzness. -/
theorem prgd_trial_radius : PRGDTrialRadius := Proof.prgd_trial_radius_of_lipGrad

/-- Every finite projected run can be realized on a compact set if the exponential map exists. -/
theorem prgd_exists : PRGDExists := Proof.prgd_run_exists
-- DOCS_END_MAIN

end Lemmata.RiemannianMinMax
