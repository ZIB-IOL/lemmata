module

public import Lemmata.RiemannianMinMax.Proof.BestResponse
public import Lemmata.RiemannianMinMax.Proof.Gaps
public import Lemmata.RiemannianMinMax.Proof.Examples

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
-- DOCS_END_MAIN

end Lemmata.RiemannianMinMax
