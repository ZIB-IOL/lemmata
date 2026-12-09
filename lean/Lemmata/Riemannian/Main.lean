module

public import Lemmata.Riemannian.Statement
public import Lemmata.Riemannian.Proof.Constants
public import Lemmata.Riemannian.Proof.Geodesics
public import Lemmata.Riemannian.Proof.Euclidean
public import Lemmata.Riemannian.Proof.Comparison
public import Lemmata.Riemannian.Proof.Moving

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
-- DOCS_END_MAIN

end Lemmata.Riemannian
