module

public import Lemmata.LinearOracleStronglyConvex.Statement
public import Lemmata.LinearOracleStronglyConvex.Bridge
public import Lemmata.LinearOracleStronglyConvex.Proof.PaperGeometry
public import Lemmata.LinearOracleStronglyConvex.Proof.ProjectionOracle
public import Lemmata.LinearOracleStronglyConvex.Proof.AccelUpper
public import Lemmata.LinearOracleStronglyConvex.Proof.FCFW
public import Lemmata.LinearOracleStronglyConvex.Proof.UCComplexity

@[expose] public section

/-!
# The optimal rate for linear-oracle optimization over strongly convex sets

Proofs of the claims in `Statement.lean`. Each is obtained from the corresponding theorem of
`Proof/`, which is stated with first-order hypotheses, through the equivalences of `Bridge.lean`.
The modules in `Proof/` are the formalization that accompanies the manuscript, with its namespace
and module headers adapted to this archive.
-/

namespace Lemmata.LinearOracleStronglyConvex

open Lemmata.FrankWolfe Lemmata.DistributionalLowerBounds.Proof Proof MeasureTheory
open scoped InnerProductSpace Gradient

universe u

-- DOCS_BEGIN_MAIN
/-- The two formulations of `α`-strong convexity of a set agree (Definition 2.1). -/
theorem stronglyConvexSet_balls : StronglyConvexSetBalls.{u} :=
  fun _ _ hα => isStronglyConvexSet_iff_curved hα

/-- Lemma 2.2: support points of strongly convex sets. -/
theorem support_points : SupportPoints.{u} := by
  intro E _ _ S α hα hS
  have hc := (isStronglyConvexSet_iff_curved hα.le).1 hS
  refine ⟨fun ν x hν hx => ⟨fun z hz => support_inequality hα hc hν hx hz,
      support_ball hα hc hν hx⟩,
    fun hK hne p hp => support_existsUnique hα hK hne hc hp,
    fun p q x z hp hq hx hz => support_lipschitz_dir hα hc hp hq hx hz,
    fun v hv p hp => support_hasGradient hα hc hv hp,
    fun u p q x z h hu hh hp hq hx hz => support_lipschitz_half hα hc hu hh hp hq hx hz⟩

/-- Lemma 2.3: a ball from two linear minimizations. -/
theorem ball_from_two_minimizations : BallFromTwoMinimizations.{u} := by
  intro E _ _ S α hα hK hS hD g sp sm hg hsp hsm
  exact inball_two_lmo hα hK ((isStronglyConvexSet_iff_curved hα.le).1 hS) hD hg hsp hsm

/-- Lemma A.1: intersections, weighted Minkowski averages and unit balls. -/
theorem intersections_and_averages : IntersectionsAndAverages.{u} := fun {_} _ _ => averages

/-- Theorem 3.1: the upper bound for Algorithm 1. -/
theorem upper_bound : UpperBound.{u} := by
  intro E _ _ _ S f lmo L μ α D ε hμ hL hα hD hε hf hK hS hdiam hlmo xin hx
  obtain ⟨hg, hLip, hlow⟩ := (isObjective_iff (hμ.le.trans hL)).1 hf
  exact Proof.upper_bound f (∇ f) (fun p => lmo (-p)) hμ hL hα hD hε hg hLip hlow hK hS.1
    ((isStronglyConvexSet_iff_curved hα.le).1 hS) hdiam (supportOracle_of_lmo hlmo) xin hx

/-- Proposition 4.1: accuracy and cost of the approximate projection (Algorithm 2). -/
theorem projection_accuracy : ProjectionAccuracy.{u} := by
  intro E _ _ S lmo α D r e hα hK hS hlmo hdiam hr he heD y c x hx hball
  exact inner_solver_bound hK hS.1 hα ((isStronglyConvexSet_iff_curved hα.le).1 hS)
    (supportOracle_of_lmo hlmo) y c x hx hr hball hdiam he heD

/-- Proposition 4.2: projected gradient descent with inexact projections. -/
theorem inexact_projected_gradient : InexactProjectedGradient.{u} := by
  intro E _ _ _ S f L μ hμ hL hc hf x δ hx hproj v hv K
  obtain ⟨hg, hLip, hlow⟩ := (isObjective_iff (hμ.le.trans hL)).1 hf
  exact projection_oracle_rate hc f (∇ f) hμ hL hg hLip hlow x hx δ hproj hv K

/-- Proposition 4.3: the accelerated outer loop. -/
theorem accelerated_outer_loop : AcceleratedOuterLoop.{u} := by
  intro E _ _ _ S f lmo L μ α D ε hμ hL hα hD hε hf hK hS hdiam hlmo xin hx
  obtain ⟨hg, hLip, hlow⟩ := (isObjective_iff (hμ.le.trans hL)).1 hf
  exact accelerated_upper_bound f (∇ f) (fun p => lmo (-p)) hμ hL hα hD hε hg hLip hlow hK hS.1
    ((isStronglyConvexSet_iff_curved hα.le).1 hS) hdiam (supportOracle_of_lmo hlmo) xin hx

/-- Proposition G.1: stopping by the duality gap. -/
theorem duality_gap_stopping : DualityGapStopping.{u} := by
  intro E _ _ _ S lmo α D hα hK hS hlmo hdiam
  have hc := (isStronglyConvexSet_iff_curved hα.le).1 hS
  refine ⟨fun r e y c hr hball he heD => certified_projection_bound hK hS.1 hα hc
      (supportOracle_of_lmo hlmo) y c hr hball hdiam he heD,
    fun f L μ ε hμ hL hD hε hf xin hx => ?_⟩
  obtain ⟨hg, hLip, hlow⟩ := (isObjective_iff (hμ.le.trans hL)).1 hf
  exact compact_upper_bound f (∇ f) (fun p => lmo (-p)) hμ hL hα hD hε hg hLip hlow hK hS.1 hc
    hdiam (supportOracle_of_lmo hlmo) xin hx

/-- Section 5.2 with Lemmas 5.2 and 5.4: the hard family. -/
theorem hard_family : HardFamily := by
  intro L μ α D hμ hμL hα hD hD2 T d f g
  have hL : 0 < L := hμ.trans_le hμL
  have hd : 0 < linearProofDimension T := by simp [linearProofDimension]
  obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 T
  have h1b : 0 < 1 - shapeRoot α D T ^ 2 := by nlinarith [hb.1, hb.2]
  have ha : 0 < hA α D T := Real.sqrt_pos.2 h1b
  refine ⟨lift_objective_constants hd hμ hμL, fun π => ?_⟩
  obtain ⟨hgeo, hdiam, hcurv, hnot⟩ := hard_geometry T π hL.le hμ hα hD hD2 hb hshape
  exact ⟨isCompact_liftedBody hd (fun i => hardWeight_nonneg _ (π i)) ha.le hb.1.le,
    (isStronglyConvexSet_iff_curved hα.le).2 hcurv, hdiam,
    fun β hβ h => hnot β hβ ((isStronglyConvexSet_iff_curved (hα.le.trans hβ.le)).1 h),
    hgeo.1, hgeo.2⟩

/-- Lemma 5.1: estimation after `T` original queries. -/
theorem estimation : Estimation := by
  refine ⟨?_, fun _ hd => hardC_sq_bound hd⟩
  intro U _ ν _ T s hm
  exact estimator_randomized_ennreal ν T s hm

/-- Lemma 5.3: one original query suffices for a linear minimization over `K_π`. -/
theorem one_query_suffices : OneQuerySuffices := by
  intro α D hα hD hD2 T π O hO hO0 P
  obtain ⟨hb, -⟩ := shapeRoot_spec hD hD2 T
  have h1b : 0 < 1 - shapeRoot α D T ^ 2 := by nlinarith [hb.1, hb.2]
  have ha : 0 < hA α D T := Real.sqrt_pos.2 h1b
  have hab : hA α D T ^ 2 + shapeRoot α D T ^ 2 = 1 := by
    unfold hA; rw [Real.sq_sqrt h1b.le]; ring
  exact lifted_lmo_eq (by simp [linearProofDimension]) π ha hb.1 hab (hEta_mem hD hD2 T)
    (by positivity) O hO hO0 P

/-- Theorem 3.2: the distributional lower bound. -/
theorem lower_bound : LowerBound := by
  intro L μ α D hμ hμL hα hD hD2 T O hO hO0 U _ ν _ S f out hfeas hmeas
  obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 T
  exact Proof.lower_bound T (hμ.trans_le hμL) hμ hα hD hD2 hb hshape O hO hO0 ν S hfeas hmeas

/-- Proposition C.1: one distribution for all horizons. -/
theorem horizon_free_lower_bound : HorizonFreeLowerBound := by
  intro L μ α D hμ hμL hα hD hD2
  have hL : 0 < L := hμ.trans_le hμL
  refine ⟨horizon_mixture_prob hDist, fun x => ?_, fun ν _ m T hT hm => ?_⟩
  · obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 x.1
    obtain ⟨-, hdiam, hcurv, hnot⟩ := hard_geometry x.1 x.2 hL.le hμ hα hD hD2 hb hshape
    exact ⟨hdiam, (isStronglyConvexSet_iff_curved hα.le).2 hcurv,
      fun β hβ h => hnot β hβ ((isStronglyConvexSet_iff_curved (hα.le.trans hβ.le)).1 h)⟩
  · exact (horizon_family hL hμ hα hD hD2 ν m hT hm).2.2

/-- Corollary 3.3: the matching oracle complexity. -/
theorem matching_complexity : MatchingComplexity := by
  intro L μ α D hμ hμL hα hD hD2 κ cLow cUp cAcc T₀
  have hL : 0 ≤ L := hμ.le.trans hμL
  have eI : ∀ T, VTrand (IsInstance L μ α D) T = VTrand (Admissible L μ α D) T :=
    VTrand_congr (isInstance_iff_admissible hL hα.le)
  have eE : ∀ T, VTrand (IsExactInstance L μ α D) T = VTrand (ExactInst L μ α D) T :=
    VTrand_congr (isExactInstance_iff_exactInst hL hα.le)
  have dI : ∀ T, VTdet (IsInstance L μ α D) T = VTdet (Admissible L μ α D) T :=
    VTdet_congr (isInstance_iff_admissible hL hα.le)
  have dE : ∀ T, VTdet (IsExactInstance L μ α D) T = VTdet (ExactInst L μ α D) T :=
    VTdet_congr (isExactInstance_iff_exactInst hL hα.le)
  obtain ⟨hord, hlow, hup, hacc, hcalls⟩ := Proof.matching_complexity hμ hμL hα hD hD2
  refine ⟨fun T => ?_, fun T => ?_, fun T hT => ?_, fun T hT => ?_, fun V hV1 hV2 ε hε => ?_⟩
  · rw [eI, eE, dI, dE]; exact hord T
  · rw [eE]; exact hlow T
  · rw [dI]; exact hup T hT
  · rw [dI]; exact hacc T hT
  · exact hcalls V (fun T => by rw [← eE]; exact hV1 T) (fun T => by rw [← dI]; exact hV2 T) ε hε

/-- Theorem 6.1: the lower bound for exact fully-corrective Frank–Wolfe. -/
theorem fully_corrective_lower_bound : FullyCorrectiveLowerBound := by
  refine ⟨fun T hT => ?_, fun ⟨C, hC⟩ => ?_⟩
  · obtain ⟨S, x₀, n₀, hK, hc, hint, hdiam, hcurv, hnot, h0, hx₀, hexp, hex, hrun⟩ :=
      fcfw_lower_bound T hT
    exact ⟨S, x₀, n₀, hK, hint, hdiam, (isStronglyConvexSet_iff_curved (by norm_num)).2 hcurv,
      fun β hβ h => hnot β hβ
        ((isStronglyConvexSet_iff_curved (le_trans (by norm_num) hβ.le)).1 h),
      h0, hx₀, hexp, hex, hrun⟩
  · exact fcfw_no_fourth_power_rate ⟨C, fun T hT S hK hc hdiam hcurv x A hrun hx z hz =>
      hC T hT S hK hdiam ((isStronglyConvexSet_iff_curved (by norm_num)).2 hcurv) x A hrun hx z hz⟩

/-- Theorem 3.4 (i): the upper bound for uniformly convex sets. -/
theorem uc_upper_bound : UCUpperBound.{u} := by
  refine ⟨?_, fun q α D hα hq hD => ucUpperK_normalize hα hq hD⟩
  intro E _ _ _ S f lmo L μ α q D ε hμ hL hα hq hD hε hf hK hc hS hdiam hlmo xin hx
  obtain ⟨hg, hLip, hlow⟩ := (isObjective_iff (hμ.le.trans hL)).1 hf
  exact Proof.uc_upper_bound f (∇ f) (fun p => lmo (-p)) hμ hL hα hq hD hε hg hLip hlow hK hc hS
    hdiam (supportOracle_of_lmo hlmo) xin hx

/-- Theorem 3.4 (ii): the lower bound for uniformly convex sets. -/
theorem uc_lower_bound : UCLowerBound := by
  intro L μ α q D hμ hμL hα hq hD hsmall T d f g rate
  have hL : 0 < L := hμ.trans_le hμL
  have hd : 0 < tightDim T := by rw [tightDim_eq]; omega
  obtain ⟨hgeom, hbound⟩ := uc_tight_lower_bound T hL hμ hα hq hD hsmall
  obtain ⟨h1, h2, h3, -, -⟩ := lift_objective_constants (c := tightSM α q D T)
    (tc := tightTc L μ α q D T) hd hμ hμL
  obtain ⟨ha, -⟩ := sqrt3_facts
  have hc : 0 ≤ tightCz (tightDim T) (T + 2) := (tightCz_pos _ (by omega)).le
  refine ⟨⟨h1, h2, h3⟩, fun π => ?_, ?_⟩
  · obtain ⟨hconv, huc, hdiam, hmem, hmin⟩ := hgeom π
    exact ⟨isCompact_liftedBodyZ (fun i => truncWeight_nonneg _ _ π i) ha.le (by norm_num) hc,
      hconv, huc, hdiam, hmem, hmin⟩
  · intro O hO hO0 U _ ν _ S out hfeas hmeas
    have h := hbound O hO hO0 ν S hfeas hmeas
    rw [ucTightRate_eq hα hq] at h
    exact h

/-- Corollary 3.5: the oracle complexity on uniformly convex sets. -/
theorem uc_matching_complexity : UCMatchingComplexity := by
  intro L μ α q D hμ hμL hα hq hD hsmall κ p cLow cUp
  have hL : 0 ≤ L := hμ.le.trans hμL
  have eR : ∀ T, VTrand (IsUCInstance L μ α q D) T = VTrand (UCAdmissible L μ α q D) T :=
    VTrand_congr (isUCInstance_iff_admissible hL)
  have eD : ∀ T, VTdet (IsUCInstance L μ α q D) T = VTdet (UCAdmissible L μ α q D) T :=
    VTdet_congr (isUCInstance_iff_admissible hL)
  obtain ⟨hord, hlow, hup, hcalls⟩ := Proof.uc_matching_complexity hμ hμL hα hq hD hsmall
  refine ⟨ucLowConst_pos (mul_pos hα (Real.rpow_pos_of_pos hD _)), fun T => ?_, fun T => ?_,
    fun T hT => ?_, fun V hV1 hV2 ε hε => ?_⟩
  · rw [eR, eD]; exact hord T
  · rw [eR]; exact hlow T
  · rw [eD]; exact hup T hT
  · exact hcalls V (fun T => by rw [← eR]; exact hV1 T) (fun T => by rw [← eD]; exact hV2 T) ε hε

/-- Corollary H.11: strongly convex sets with small `αD`. -/
theorem small_curvature_lower_bound : SmallCurvatureLowerBound := by
  intro L μ α D hμ hμL hα hD hsmall T
  have hL : 0 < L := hμ.trans_le hμL
  have hs' : (2 : ℝ) ^ (2 : ℝ) * (α / 2) * D ^ ((2 : ℝ) - 1) ≤ 1 := by
    rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; nlinarith
  refine ⟨fun π => ?_, ?_⟩
  · obtain ⟨hconv, huc, -⟩ :=
      (uc_tight_lower_bound (q := 2) (α := α / 2) T hL hμ (by positivity) le_rfl hD hs').1 π
    exact ⟨hconv, huc⟩
  · have h := VTrand_small_curvature_lower hμ hμL hα hD hsmall T
    rw [VTrand_congr (isInstance_iff_admissible hL.le hα.le)]
    exact h
-- DOCS_END_MAIN

end Lemmata.LinearOracleStronglyConvex
