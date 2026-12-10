module

public import Lemmata.Riemannian.Statement
public import Lemmata.Riemannian.Proof.Constants
public import Lemmata.Riemannian.Proof.Geodesics
public import Lemmata.Riemannian.Proof.Euclidean
public import Lemmata.Riemannian.Proof.Comparison
public import Lemmata.Riemannian.Proof.Moving
public import Lemmata.Riemannian.Proof.Functions
public import Lemmata.Riemannian.Proof.Proximal
public import Lemmata.Riemannian.Proof.Exponential
public import Lemmata.Riemannian.Proof.Sequences
public import Lemmata.Riemannian.Proof.Saddle

@[expose] public section

/-!
# The results of the core

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

namespace Lemmata.Riemannian

-- DOCS_BEGIN_MAIN
theorem zeta_bounds : ZetaBounds := fun κ _ hr =>
  ⟨one_le_zeta κ hr, le_zeta κ hr, zeta_le κ hr⟩

theorem zeta_monotone : ZetaMonotone := fun κ _ _ hr hrs => zeta_mono κ hr hrs

theorem delta_bounds : DeltaBounds := fun κ _ _ hr hrs hπ =>
  ⟨delta_anti κ hr hrs hπ, delta_le_one κ hr fun h =>
    (mul_le_mul_of_nonneg_right hrs (Real.sqrt_nonneg κ)).trans_lt (hπ h)⟩

theorem constants_flat : ConstantsFlat := fun κ r =>
  ⟨fun h => zeta_of_nonneg h r, fun h => delta_of_nonpos h r, zeta_zero κ, delta_zero κ⟩

theorem geodesic_endpoints : GeodesicEndpoints := fun x y => ⟨geodesic_zero x y, geodesic_one x y⟩

theorem geodesic_dist : GeodesicDist := fun x y _ _ hs ht => dist_geodesic_geodesic x y hs ht

theorem geodesic_parts : GeodesicParts := fun x y _ _ hs ht =>
  ⟨geodesic_symm x y ht, geodesic_geodesic x y hs ht⟩

theorem logMap_at_geodesic : LogMapAtGeodesic := fun x y _ ht =>
  ⟨logMap_geodesic_start x y ht, logMap_geodesic_end x y ht⟩

theorem transport_adjoint : TransportAdjoint := fun x y u w => inner_transport x y u w

theorem euclidean_curvatureBounds : EuclideanCurvatureBounds := euclidean_curvatureBounds_aux

theorem cosineLower_nonpos : CosineLowerNonpos := fun _ hL hκ x y p => hL.of_nonpos hκ x y p

theorem sqDist_geodesic : SqDistGeodesic := fun _ hL hκ x y p _ ht =>
  ⟨hL.sq_dist_geodesic_le hκ x y p ht, hL.dist_geodesic_le_max hκ x y p ht⟩

theorem logMap_nonexpansive : LogMapNonexpansive := fun _ hL hκ z x y =>
  hL.norm_logMap_sub_le hκ z x y

theorem moving_hyperplanes_lower : MovingHyperplanesLower := fun _ hL x y p _ hD hπ =>
  hL.moving_hyperplanes x y p hD hπ

theorem moving_hyperplanes_upper : MovingHyperplanesUpper := fun _ hU x y p _ hx hy =>
  hU.moving_hyperplanes x y p hx hy

theorem moving_quadratics_upper : MovingQuadraticsUpper := fun _ hU x y p zx _ _ hr hy hx hy' =>
  hU.moving_quadratics x y p zx hr hy hx hy'

theorem moving_quadratics_lower : MovingQuadraticsLower := fun _ hL x y p zx _ _ hr hy hD hπ =>
  hL.moving_quadratics x y p zx hr hy hD hπ

theorem moving_quadratics_inexact_upper : MovingQuadraticsInexactUpper :=
  fun _ _ hU hH x y p zx ax _ _ _ hr hy hD hπ hξ =>
    moving_quadratics_inexact_le x y p zx ax hU hH hr hy hD hπ hξ

theorem moving_quadratics_inexact_lower : MovingQuadraticsInexactLower :=
  fun _ _ hL hH x y p zx ax _ _ _ hr hy hD hπ hξ =>
    moving_quadratics_inexact_ge x y p zx ax hL hH hr hy hD hπ hξ

theorem transport_logMap_lipschitz : TransportLogMapLipschitz := fun _ _ hH hκ x y p _ hD =>
  hH.norm_transport_logMap_sub_le hκ x y p hD

theorem transport_logMap_lipschitz_hadamard : TransportLogMapLipschitzHadamard :=
  fun _ _ hL hH hκ x y p => by
    have h := hH.norm_transport_logMap_sub_le hκ x y p
      (D := max (dist p x) (dist p y)) fun t ht => hL.dist_geodesic_le_max hκ x y p ht
    rwa [dist_comm p x, dist_comm p y] at h

theorem zeta_scaling : ZetaScaling := fun κ _ _ =>
  ⟨fun hc hr => zeta_mul_le κ hc hr, fun hκ hr => zeta_lt hκ hr⟩

theorem geodesic_intermediate : GeodesicIntermediate := fun x y p _ h0 h1 =>
  exists_dist_geodesic_eq x y p h0 h1

theorem quadrilateral_inequality : QuadrilateralInequality := fun _ hL hκ a b c d =>
  hL.quadrilateral hκ a b c d

theorem constants_curvature : ConstantsCurvature := fun _ _ _ hκ hr =>
  ⟨zeta_anti_curvature hκ hr, fun hπ => delta_anti_curvature hκ hr hπ⟩

theorem curvatureBounds_mono : CurvatureBoundsMono := fun _ _ _ _ hmin hmax =>
  ⟨fun h => h.mono hmin, fun h => h.mono hmax, fun h => h.mono hmin hmax,
    fun h => h.mono hmin hmax⟩

theorem closedBall_gConvex : ClosedBallGConvex := fun _ hL hκ p r =>
  hL.gConvexSet_closedBall hκ p r

theorem firstOrder_convex : FirstOrderConvex := fun _ _ _ _ hX hf =>
  hf.stronglyGeodesicallyConvexOn hX

theorem sqDist_smooth : SqDistSmooth := fun _ hU p D => hU.gSmoothOn_sqDist p D

theorem sqDist_stronglyConvex : SqDistStronglyConvex := fun _ hL p X =>
  ⟨fun _ hD hπ => hL.stronglyGConvexOn_sqDist p hD hπ,
    fun hκ => hL.stronglyGConvexOn_sqDist_of_nonpos hκ p X⟩

theorem sum_rules : SumRules := fun _ _ _ _ _ _ _ =>
  ⟨fun hf hg => hf.add hg, fun hf hg => hf.add hg⟩

theorem scale_rules : ScaleRules := fun _ _ _ _ _ hc =>
  ⟨fun hf => hf.smul hc, fun hf => hf.smul hc⟩

theorem zero_gradient : ZeroGradient := fun _ _ _ _ _ _ hxs hy hg =>
  ⟨fun hf => hf.add_le_of_grad_eq_zero hxs hg hy, fun hf => hf.le_of_grad_eq_zero hxs hg hy⟩

theorem gradient_domination : GradientDomination := fun _ _ _ _ hf hμ _ hx _ hy =>
  hf.sub_le_norm_sq hμ hx hy

theorem firstOrder_optimality : FirstOrderOptimality := fun _ _ _ _ _ hX hf hxs hmin _ hy =>
  hf.inner_nonneg_of_isMinOn hX hxs hmin hy

theorem quadratic_growth : QuadraticGrowth := fun _ _ _ _ hX hf hxs hmin _ hy =>
  hf.add_le_of_isMinOn hX hxs hmin hy

theorem gradient_step : GradientStep := fun _ _ _ _ _ _ _ hf hx hx' hstep =>
  hf.gradient_step hx hx' hstep

theorem gradient_monotone : GradientMonotone := fun _ _ _ _ hf _ hx _ hy =>
  ⟨hf.mul_sq_dist_le_inner hx hy, hf.mul_dist_le_norm hx hy⟩

theorem lipschitzGrad_smooth : LipschitzGradSmooth := fun _ _ _ _ _ hX hf hg =>
  hg.gSmoothOn hf hX

theorem gradient_unique : GradientUnique := fun _ _ _ _ _ hc hs _ hx hdir =>
  grad_eq_of_gConvexOn_of_gSmoothOn hc hs hx hdir

theorem geodesicAverage_jensen : GeodesicAverageJensen := fun _ _ _ _ hX hf hw t hx =>
  ⟨geodesicAverage_mem hX hw t hx, hf.sum_mul_geodesicAverage_le hX hw t hx⟩

theorem geodesicAverage_uniform : GeodesicAverageUniform := fun _ _ _ hX hf t hx =>
  hf.geodesicAverage_uniform_le hX t hx

theorem prox_fejer : ProxFejer := fun _ _ _ _ _ _ hη hp hzs hmin => hp.dist_le hη hzs hmin

theorem prox_optimality : ProxOptimality := fun _ hU _ _ _ _ _ _ hX hf hη hp =>
  hU.isSubgradientOn_of_isProximalPoint hX hf hη hp

theorem prox_of_subgradient : ProxOfSubgradient := fun _ hL _ _ _ _ _ _ _ hη hsub hy hD hπ =>
  hL.prox_add_le hη hsub hy hD hπ

theorem prox_nonexpansive : ProxNonexpansive := fun _ hL hκ _ _ _ _ _ _ _ hη hpx hpy hx hy =>
  hL.dist_prox_le hκ hη hpx hpy hx hy

theorem prox_nonexpansive_points : ProxNonexpansivePoints :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ hX hf hη hx hy => hx.dist_le_dist hU hL hκ hX hf hη hy

theorem projection_obtuse : ProjectionObtuse := fun _ hU _ _ _ hX hp _ hy =>
  hU.inner_le_zero_of_isProjection hX hp hy

theorem projection_nonexpansive : ProjectionNonexpansive := fun _ _ hU hL hκ _ _ _ hX hp =>
  ⟨fun _ hy => ⟨hL.sq_dist_add_sq_dist_le hκ (hU.inner_le_zero_of_isProjection hX hp hy),
      dist_le_of_isProjection hU hL hκ hX hp hy⟩,
    fun _ hq => hq.eq hU hL hκ hX hp⟩

theorem expMap_spec : ExpMapSpec := fun x y w _ =>
  ⟨logMap_expMap x w, expMap_logMap x y, dist_expMap x w, fun ht => geodesic_eq_expMap x y ht⟩

theorem expMap_runs : ExpMapRuns := fun V x₀ => exists_run V x₀

theorem gradient_unique_interior : GradientUniqueInterior := fun _ _ _ _ _ hc hs _ hx =>
  grad_eq_of_mem_interior hc hs hx

theorem transport_logMap_lipschitz_general : TransportLogMapLipschitzGeneral :=
  fun _ _ hH x y p _ hD hπ => hH.norm_transport_logMap_sub_le_max x y p hD hπ

theorem product_spec : ProductSpec := fun z w a b _ =>
  ⟨prod_dist_sq z w, prod_inner z a b, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem product_curvature : ProductCurvature := fun _ _ =>
  ⟨fun hM hN => hM.prod hN, fun hM hN => hM.prod hN, fun hM hN => hM.prod hN,
    fun hM hN => hM.prod hN⟩

theorem product_sets : ProductSets := fun _ _ w z t =>
  ⟨fun hX hY => hX.prod hY, geodesicAverage_fst w z t, geodesicAverage_snd w z t⟩

theorem saddlePoint_iff : SaddlePointIff := fun _ _ _ _ _ => isSaddlePointOn_iff

theorem saddle_gap : SaddleGap := fun _ _ _ _ _ _ _ hw hc => hw.gap_le hc

theorem saddleProx_fejer : SaddleProxFejer := fun _ _ _ _ _ _ _ hη hp hzs =>
  hp.dist_le hη hzs

theorem saddleProx_optimality : SaddleProxOptimality :=
  fun _ _ hM hN _ _ _ _ _ _ hX hY hf hη hp =>
    ⟨isSaddleSubgradientOn_of_isSaddleProximalPoint hM hN hX hY hf hη hp,
      fun _ hzs => inner_le_zero_of_isSaddleProximalPoint hM hN hX hY hf hη hp hzs⟩

theorem saddle_jensen : SaddleJensen := fun _ _ _ _ _ t hX hY hf hz hc =>
  ⟨geodesicAverage_mem_prodSet hX hY t hz, hf.geodesicAverage_gap_le hX hY t hz hc⟩

theorem product_bound : ProductBound := fun _ T hc =>
  ⟨prod_inv_one_sub_inv_sq hc T, prod_inv_one_sub_inv_sq_le hc T⟩

theorem sum_bound : SumBound := sum_inv_add_two_sq_le_one
-- DOCS_END_MAIN

end Lemmata.Riemannian
