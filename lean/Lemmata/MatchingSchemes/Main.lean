module

public import Lemmata.MatchingSchemes.Statement
public import Lemmata.MatchingSchemes.Proof.Problem
public import Lemmata.MatchingSchemes.Proof.Polytope
public import Lemmata.MatchingSchemes.Proof.CommonInfo

public section

namespace Lemmata.MatchingSchemes

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem mutualInfo_sqrt : MutualInfoSqrt := fun P hP => mutualInfo_ge_sum_sq P hP

theorem twoIntersecting_triples : TwoIntersectingTriples := fun hk F h3 h2 =>
  card_le_of_two_intersecting hk F h3 h2

theorem crossing_parity : CrossingParity := fun _ hμ U => odd_crossing_iff hμ U

theorem matchingSlack_entries : MatchingSlackEntries := fun ε μ hμ U hU =>
  ⟨insideEdges_le hμ hU, matching_slack_eq ε μ U⟩

theorem matchingSlack_rank : MatchingSlackRank := fun _ hε0 hε1 => by
  obtain ⟨c, hc, n₀, h⟩ := nonnegRank_matchingSlack_ge hε0 hε1
  exact ⟨c, hc, n₀, fun V _ _ hV hn => natCast_lt_of_forall_le fun r hr => h V hV hn r hr⟩

theorem matchingOddSets_lower : MatchingOddSetsLower := fun _ hε0 hε1 => by
  obtain ⟨c, hc, n₀, h⟩ := fcMatchingOddSets_ge hε0 hε1
  exact ⟨c, hc, n₀, fun V _ _ hV hn k hk => natCast_lt_of_forall_le
    (fun r hr => sub_le_iff_le_add.mpr (h V hV hn r hr)) k (lt_sub_iff_add_lt.mpr hk)⟩

theorem matchingOddSets_upper : MatchingOddSetsUpper := fun _ _ _ _ hε =>
  fcMatchingOddSets_le hε

theorem matchingNumber_spec : MatchingNumberSpec := fun G =>
  ⟨fun μ hμ => matchingValue_le_matchingNumber G ⟨μ, hμ⟩, exists_matchingValue_eq G⟩

theorem matchingOddSets_subproblem : MatchingOddSetsSubproblem := fun _ _ _ _ hε0 hε1 hV hn =>
  fcMatchingOddSets_le_fcMatching hε0 hε1 hV hn

theorem matchingProblem_lower : MatchingProblemLower := fun _ hε0 hε1 => by
  classical
  obtain ⟨c, hc, n₀, h⟩ := fcMatching_ge hε0 hε1
  exact ⟨c, hc, n₀, fun V _ hV hn k hk => natCast_lt_of_forall_le
    (fun r hr => sub_le_iff_le_add.mpr (h V hV hn r hr)) k (lt_sub_iff_add_lt.mpr hk)⟩

theorem matching_noFPSRS : MatchingNoFPSRS := fun C d => by
  obtain ⟨n, ε, hε0, hε1, h⟩ := fcMatching_not_poly C d
  refine ⟨n, ε, hε0, hε1, fun k hk => ?_⟩
  by_contra hle
  push Not at hle
  exact absurd (h k hle) (not_lt.mpr hk)

theorem xc_perfectMatchingPolytope : XcPerfectMatchingPolytope := by
  obtain ⟨c, hc, n₀, h⟩ := xc_perfectMatchingPolytope_ge
  exact ⟨c, hc, n₀, fun V _ _ hV hn => natCast_lt_of_forall_le fun r hr => h V hV hn r hr⟩

theorem matching_commonInfo : MatchingCommonInfo := fun _ _ hq hq3 hε hqε =>
  commonInfoGiven_matching_ge hq hq3 hε hqε
-- DOCS_END_MAIN

end Lemmata.MatchingSchemes
