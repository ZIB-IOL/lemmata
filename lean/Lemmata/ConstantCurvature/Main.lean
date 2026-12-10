module

public import Lemmata.ConstantCurvature.Statement
public import Lemmata.ConstantCurvature.Proof.Hyperboloid
public import Lemmata.ConstantCurvature.Proof.Comparison
public import Lemmata.ConstantCurvature.Proof.Scaled

@[expose] public section

/-!
# Spaces of constant curvature: the results

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

namespace Lemmata.ConstantCurvature

open Lemmata.Riemannian

-- DOCS_BEGIN_MAIN
theorem hyperboloid_points : HyperboloidPoints :=
  ⟨fun x => ⟨x.mink_vec_self, x.time_pos⟩, fun ξ h hpos => ⟨⟨ξ.2⟩, Hyperbolic.vec_mk h hpos⟩,
    Hyperbolic.vec_injective⟩

theorem reverse_cauchy_schwarz : ReverseCauchySchwarz := fun x y =>
  ⟨Hyperbolic.mink_vec_le x y, fun h => Hyperbolic.eq_of_mink_vec x y h,
    fun h => h ▸ x.mink_vec_self⟩

theorem tangent_frame : TangentFrame := fun x =>
  ⟨fun w => ⟨x.mink_vec_push w, x.pull_push w⟩, fun _ h => x.push_pull h,
    fun _ _ hξ hη => x.inner_pull hξ hη⟩

theorem hyperbolic_distance : HyperbolicDistance := fun x y => Hyperbolic.cosh_dist x y

theorem hyperbolic_logarithm : HyperbolicLogarithm := fun x y =>
  ⟨x.mink_vec_ambLog y, x.mink_ambLog_self y, rfl, x.vec_eq_cosh_add y⟩

theorem hyperbolic_exponential : HyperbolicExponential := fun x w =>
  ⟨x.vec_expPt w, x.dist_expPt w, fun y => x.expPt_logVec y⟩

theorem hyperbolic_geodesic : HyperbolicGeodesic := fun x y hd _ ht =>
  Hyperbolic.vec_geodesic x y hd ht

theorem hyperbolic_transport : HyperbolicTransport := fun x y =>
  ⟨fun _ => rfl, fun ξ => x.mink_vec_ambTransport y ξ,
    fun _ _ hξ hη => x.mink_ambTransport y hξ hη,
    fun _ h => x.ambTransport_of_mink_eq_zero y h, x.ambTransport_ambLog y⟩

theorem hyperbolic_law_of_cosines : HyperbolicLawOfCosines := fun x y p =>
  Hyperbolic.cosh_dist_eq x y p

theorem trigonometric_distance_bound : TrigonometricDistanceBound :=
  fun _ _ _ _ _ hκ ha hb hc hk1 hk2 h => trig_bound hκ ha hb hc hk1 hk2 h

theorem hyperbolic_cosineUpper : HyperbolicCosineUpper := Hyperbolic.cosineUpper

theorem hyperbolic_cosineLower : HyperbolicCosineLower := Hyperbolic.cosineLower

theorem hyperbolic_hessianBound : HyperbolicHessianBound := Hyperbolic.hessianBound

theorem hyperbolic_curvatureBounds : HyperbolicCurvatureBounds := fun _ _ hmin hmax =>
  (curvatureBounds_mono (-1) (-1) _ _ hmin hmax).2.2.2
    ⟨Hyperbolic.cosineUpper, Hyperbolic.cosineLower, Hyperbolic.hessianBound⟩

theorem scaled_spec : ScaledSpec := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem scaled_exponential : ScaledExponential := fun _ _ => rfl

theorem scaled_constants : ScaledConstants := fun _ κ r hs =>
  ⟨zeta_div_sq hs κ r, delta_div_sq hs κ r⟩

theorem scaled_curvature : ScaledCurvature := fun _ _ =>
  ⟨Scaled.cosineUpper, Scaled.cosineLower, Scaled.hessianBound, Scaled.curvatureBounds⟩

theorem hyperbolic_curvature : HyperbolicCurvature := fun _ _ _ _ hmin hmax =>
  hyperbolic_scaled hmin hmax

theorem exists_modelSpace : ExistsModelSpace := fun _ hκ => exists_space hκ

theorem hyperbolic_product : HyperbolicProduct := fun s s' _ _ _ _ hmin hmin' hmax => by
  have h0 : -(1 / s ^ 2) ≤ (0 : ℝ) := neg_nonpos.mpr (by positivity)
  have h0' : -(1 / s' ^ 2) ≤ (0 : ℝ) := neg_nonpos.mpr (by positivity)
  exact ⟨(product_curvature _ _).2.2.2 (hyperbolic_scaled hmin (h0.trans hmax))
      (hyperbolic_scaled hmin' (h0'.trans hmax)),
    (product_curvature _ _).2.2.2 (hyperbolic_scaled hmin (h0.trans hmax))
      ((curvatureBounds_mono 0 0 _ _ (hmin.trans h0) hmax).2.2.2 euclidean_curvatureBounds)⟩
-- DOCS_END_MAIN

end Lemmata.ConstantCurvature
