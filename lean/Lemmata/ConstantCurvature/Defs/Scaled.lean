module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Scaling a geodesic space

For a positive real number `s`, the space `Scaled s M` has the points of `M` and the distances of
`M` multiplied by `s`. Its tangent spaces, geodesics and transport are those of `M`, and its
logarithm is `s` times the logarithm of `M`. Scaling by `s` divides the curvature by `s²`.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u v

/-- The space `M` with all distances multiplied by `s`: a type of its own, with one field. -/
structure Scaled (s : ℝ) (M : Type u) where
  /-- The point of `M`. -/
  point : M

namespace Scaled

variable {s : ℝ} {M : Type u}

theorem ext' {x y : Scaled s M} (h : x.point = y.point) : x = y := by
  cases x
  cases y
  simp_all

variable [hs : Fact (0 < s)] [MetricSpace M]

/-- **The scaled metric**: `s` times the distance of `M`. -/
noncomputable instance metricSpace : MetricSpace (Scaled s M) where
  dist x y := s * dist x.point y.point
  dist_self x := by rw [dist_self, mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hs.out.le
  eq_of_dist_eq_zero h :=
    ext' (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs.out.ne'))

theorem dist_eq (x y : Scaled s M) : dist x y = s * dist x.point y.point := rfl

variable {T : M → Type v} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T]

/-- **The scaled space is a geodesic space**, with the logarithm of `M` multiplied by `s`. -/
noncomputable instance geodesicSpace : GeodesicSpace (Scaled s M) (fun x => T x.point) where
  logMap x y := s • logMap x.point y.point
  geodesic x y t := ⟨geodesic x.point y.point t⟩
  transport x y := transport x.point y.point
  laws := by
    have l := GeodesicSpace.laws (M := M) (T := T)
    refine ⟨fun x y => ?_, fun x y y' h => ?_, fun x y t ht => ?_, fun x y t ht => ?_,
      fun x y t ht => ?_, fun x y => ?_, fun x y a => l.2.2.2.2.2.2.1 _ _ a,
      fun x a => l.2.2.2.2.2.2.2 _ a⟩
    · rw [norm_smul, Real.norm_of_nonneg hs.out.le, l.1]
      rfl
    · exact ext' (l.2.1 _ (smul_right_injective _ hs.out.ne' h))
    · change s • logMap x.point (geodesic x.point y.point t) = t • s • logMap x.point y.point
      rw [l.2.2.1 _ _ t ht, smul_comm]
    · change s • logMap y.point (geodesic x.point y.point t) =
        (1 - t) • s • logMap y.point x.point
      rw [l.2.2.2.1 _ _ t ht, smul_comm]
    · change t • s • logMap (geodesic x.point y.point t) y.point +
        (1 - t) • s • logMap (geodesic x.point y.point t) x.point = 0
      rw [smul_comm t s, smul_comm (1 - t) s, ← smul_add, l.2.2.2.2.1 _ _ t ht, smul_zero]
    · change transport x.point y.point (s • logMap x.point y.point) =
        -(s • logMap y.point x.point)
      rw [map_smul, l.2.2.2.2.2.1, smul_neg]

theorem logMap_eq (x y : Scaled s M) : logMap x y = s • logMap x.point y.point := rfl

theorem geodesic_point (x y : Scaled s M) (t : ℝ) :
    (geodesic x y t).point = geodesic x.point y.point t := rfl

theorem transport_eq (x y : Scaled s M) (a : T x.point) :
    transport x y a = transport x.point y.point a := rfl

/-- **The exponential map of the scaled space.** -/
noncomputable instance hasExpMap [HasExpMap M T] : HasExpMap (Scaled s M) (fun x => T x.point) where
  expMap x a := ⟨expMap x.point (s⁻¹ • a)⟩
  logMap_expMap x a := by
    change s • logMap x.point (expMap x.point (s⁻¹ • a)) = a
    rw [HasExpMap.logMap_expMap, smul_smul, mul_inv_cancel₀ hs.out.ne', one_smul]

end Scaled

end Lemmata.ConstantCurvature
